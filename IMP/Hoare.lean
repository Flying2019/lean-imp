import IMP.Semantics
import IMP.Notation
import IMP.Automation
import Smt

namespace IMP

abbrev Assertion := State → Prop

instance : Coe Prop Assertion where
  coe P := fun _ => P

instance (α : Sort u) : Coe (α → Prop) (α → Assertion) where
  coe f := fun a => (f a : Assertion)

theorem coeProp_apply (P : Prop) (σ : State) : (P : Assertion) σ ↔ P := Iff.rfl

theorem coeFunProp_apply {α : Sort u} (f : α → Prop) (a : α) (σ : State) :
  ((f : α → Assertion) a) σ ↔ f a := Iff.rfl

@[simp] def entails (P Q : Assertion) : Prop := ∀ σ, P σ → Q σ

@[simp] def HoareTriple (P : Assertion) (c : Com) (Q : Assertion) : Prop :=
  ∀ σ σ', P σ → Eval c σ σ' → Q σ'

@[simp] theorem evalA_var_update_nat (σ : State) (x : String) (n : Nat) :
    evalA (.var x) (σ.update x (.nat n)) = n := by
  simp [evalA]

namespace Assertion

@[simp] def preAssignNat (x : String) (a : AExp) (Q : Assertion) : Assertion :=
  fun σ => Q (σ.update x (.nat (evalA a σ)))

@[simp] def preAssignBool (x : String) (b : BExp) (Q : Assertion) : Assertion :=
  fun σ => Q (σ.update x (.bool (evalB b σ)))

@[simp] def preAssignArray (x : String) (arr : ArrayExp) (Q : Assertion) : Assertion :=
  fun σ => Q (σ.update x (.array (evalArray arr σ)))

end Assertion

@[simp] theorem hoare_skip (P : Assertion) : HoareTriple P Com.skip P := by
  intro σ σ' hσ hEval
  cases hEval
  simpa using hσ

@[simp] theorem hoare_assignNat (Q : Assertion) (x : String) (a : AExp) :
  HoareTriple (Assertion.preAssignNat x a Q) (Com.assignNat x a) Q := by
  intro σ σ' hPre hEval
  cases hEval with
  | evalAssignNat _ _ _ _ hn =>
      simpa [Assertion.preAssignNat, hn] using hPre

@[simp] theorem hoare_assignBool (Q : Assertion) (x : String) (b : BExp) :
  HoareTriple (Assertion.preAssignBool x b Q) (Com.assignBool x b) Q := by
  intro σ σ' hPre hEval
  cases hEval with
  | evalAssignBool _ _ _ _ hb =>
      simpa [Assertion.preAssignBool, hb] using hPre

@[simp] theorem hoare_assignArray (Q : Assertion) (x : String) (arr : ArrayExp) :
  HoareTriple (Assertion.preAssignArray x arr Q) (Com.assignArray x arr) Q := by
  intro σ σ' hPre hEval
  cases hEval with
  | evalAssignArray _ _ _ _ harr =>
      simpa [Assertion.preAssignArray, harr] using hPre

@[simp] theorem hoare_seq {P R Q : Assertion} {c₁ c₂ : Com}
  (h₁ : HoareTriple P c₁ R) (h₂ : HoareTriple R c₂ Q) :
  HoareTriple P (Com.seq c₁ c₂) Q := by
  intro σ σ' hP hEval
  cases hEval with
  | evalSeq _ _ _ σ₂ _ hEval₁ hEval₂ =>
      exact h₂ σ₂ σ' (h₁ σ σ₂ hP hEval₁) hEval₂

@[simp] theorem hoare_if {P Q : Assertion} {b : BExp} {c₁ c₂ : Com}
  (hThen : HoareTriple (fun σ => P σ ∧ evalB b σ = true) c₁ Q)
  (hElse : HoareTriple (fun σ => P σ ∧ evalB b σ = false) c₂ Q) :
  HoareTriple P (Com.ite b c₁ c₂) Q := by
  intro σ σ' hP hEval
  cases hEval with
  | evalIfTrue _ _ _ _ _ hb hEval₁ =>
      exact hThen σ σ' ⟨hP, hb⟩ hEval₁
  | evalIfFalse _ _ _ _ _ hb hEval₂ =>
      exact hElse σ σ' ⟨hP, hb⟩ hEval₂

@[simp] theorem hoare_while {I : Assertion} {b : BExp} {c : Com}
  (hBody : HoareTriple (fun σ => I σ ∧ evalB b σ = true) c I) :
  HoareTriple I (Com.while b c) (fun σ => I σ ∧ evalB b σ = false) := by
  intro σ σ' hI hEval
  have loopSound :
    ∀ {cmd σ σ'}, Eval cmd σ σ' →
    cmd = Com.while b c →
    I σ → I σ' ∧ evalB b σ' = false := by
    intro cmd σ σ' hEval'
    induction hEval' with
    | @evalSkip σ =>
        intro hCmd hI'
        cases hCmd
    | @evalAssignNat σ x a n _ =>
        intro hCmd hI'
        cases hCmd
    | @evalAssignBool σ x b' bv _ =>
        intro hCmd hI'
        cases hCmd
    | @evalAssignArray σ x arr arrv _ =>
        intro hCmd hI'
        cases hCmd
    | @evalSeq c₁ c₂ σ₁ σ₂ σ₃ _ _ ih₁ ih₂ =>
        intro hCmd hI'
        cases hCmd
    | @evalIfTrue b' c₁ c₂ σ₁ σ₂ _ _ ih =>
        intro hCmd hI'
        cases hCmd
    | @evalIfFalse b' c₁ c₂ σ₁ σ₂ _ _ ih =>
        intro hCmd hI'
        cases hCmd
    | @evalWhileFalse b' c' σ hb =>
        intro hCmd hI'
        cases hCmd
        exact And.intro hI' hb
    | @evalWhileTrue b' c' σ₁ σ₂ σ₃ hb hEvalBody hEvalWhile ihBody ihWhile =>
        intro hCmd hI'
        cases hCmd
        have hMid : I σ₂ := hBody σ₁ σ₂ ⟨hI', hb⟩ hEvalBody
        exact ihWhile rfl hMid
  exact loopSound hEval rfl hI

@[simp] theorem hoare_consequence {P P' Q Q' : Assertion} {c : Com}
  (hPre : entails P' P)
  (hPost : entails Q Q')
  (h : HoareTriple P c Q) :
  HoareTriple P' c Q' := by
  intro σ σ' hP' hEval
  exact hPost σ' (h σ σ' (hPre σ hP') hEval)

end IMP

syntax (name := hoareTripleNotation) "{ " term " }=[ " term " ]=>{ " term " }" : term

macro_rules
  | `(hoareTripleNotation|{ $P }=[ $c ]=>{ $Q }) => `(IMP.HoareTriple $P $c $Q)

namespace IMP

open scoped IMPNotation


@[simp] def tautGuard : BExp := ("flag" || !"flag")

@[simp] def writeGuard : Com := "ok" :=b tautGuard

/--
Even without unfolding any cases on the flag, `lean-smt` (via `simp_smt`) proves
that writing a tautological guard always stores `true` in `"ok"`.
-/
theorem hoare_writeGuard_true :
  { True }=[ writeGuard ]=>{ fun σ => evalB (.var "ok") σ = true } := by
  classical
  have hPre : entails True
      (Assertion.preAssignBool "ok" tautGuard (fun σ => evalB (.var "ok") σ = true)) := by
    intro σ _
    change evalB (.var "ok") (σ.update "ok" (.bool (evalB tautGuard σ))) = true
    simp_smt
  have hPost : entails (fun σ => evalB (.var "ok") σ = true)
      (fun σ => evalB (.var "ok") σ = true) := by
    intro _ h; exact h
  simpa [writeGuard] using
    hoare_consequence hPre hPost (hoare_assignBool (fun σ => evalB (.var "ok") σ = true) "ok" tautGuard)

end IMP
