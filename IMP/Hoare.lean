import IMP.Semantics
import IMP.Notation
import IMP.Automation
import Smt
import Lean.Elab.Tactic

namespace IMP

abbrev Assertion := State → Prop

instance : Coe Prop Assertion where
  coe P := fun _ => P

instance (α : Sort u) : Coe (α → Prop) (α → Assertion) where
  coe f := fun a => (f a : Assertion)

instance : Coe BExp Assertion where
  coe b := fun σ => evalB b σ = true

@[simp] theorem coeBExp_apply (b : BExp) (σ : State) :
  (b : Assertion) σ ↔ evalB b σ = true := Iff.rfl

theorem coeProp_apply (P : Prop) (σ : State) : (P : Assertion) σ ↔ P := Iff.rfl

theorem coeFunProp_apply {α : Sort u} (f : α → Prop) (a : α) (σ : State) :
  ((f : α → Assertion) a) σ ↔ f a := Iff.rfl

@[simp] def entails (P Q : Assertion) : Prop := ∀ σ, P σ → Q σ

@[simp] theorem entails_refl (P : Assertion) : entails P P := by
  intro _ h; exact h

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

@[simp] theorem hoare_false_pre (c : Com) (Q : Assertion) :
  HoareTriple (fun _ => False) c Q := by
  intro _ _ hFalse _
  exact False.elim hFalse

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

@[simp] theorem hoare_assignNat_of_entails (P Q : Assertion) (x : String) (a : AExp)
  (hPre : entails P (Assertion.preAssignNat x a Q)) :
  HoareTriple P (Com.assignNat x a) Q := by
  exact hoare_consequence hPre (by intro _ h; exact h) (hoare_assignNat Q x a)

@[simp] theorem hoare_assignBool_of_entails (P Q : Assertion) (x : String) (b : BExp)
  (hPre : entails P (Assertion.preAssignBool x b Q)) :
  HoareTriple P (Com.assignBool x b) Q := by
  exact hoare_consequence hPre (by intro _ h; exact h) (hoare_assignBool Q x b)

@[simp] theorem hoare_assignArray_of_entails (P Q : Assertion) (x : String) (arr : ArrayExp)
  (hPre : entails P (Assertion.preAssignArray x arr Q)) :
  HoareTriple P (Com.assignArray x arr) Q := by
  exact hoare_consequence hPre (by intro _ h; exact h) (hoare_assignArray Q x arr)

@[simp] theorem hoare_if_guard_true {P Q : Assertion} {b : BExp} {c₁ c₂ : Com}
  (hGuard : entails P (fun σ => evalB b σ = true))
  (hThen : HoareTriple P c₁ Q) :
  HoareTriple P (Com.ite b c₁ c₂) Q := by
  have hThen' : HoareTriple (fun σ => P σ ∧ evalB b σ = true) c₁ Q := by
    have hPre : entails (fun σ => P σ ∧ evalB b σ = true) P := by
      intro σ h; exact h.left
    exact hoare_consequence hPre (by intro _ h; exact h) hThen
  have hElsePre : entails (fun σ => P σ ∧ evalB b σ = false) False := by
    intro σ h
    have hTrue := hGuard σ h.left
    exact (by simpa [hTrue] using h.right)
  have hElse : HoareTriple (fun σ => P σ ∧ evalB b σ = false) c₂ Q := by
    refine hoare_consequence hElsePre (by intro _ h; exact h) (hoare_false_pre c₂ Q)
  exact hoare_if hThen' hElse

@[simp] theorem hoare_if_guard_false {P Q : Assertion} {b : BExp} {c₁ c₂ : Com}
  (hGuard : entails P (fun σ => evalB b σ = false))
  (hElse : HoareTriple P c₂ Q) :
  HoareTriple P (Com.ite b c₁ c₂) Q := by
  have hElse' : HoareTriple (fun σ => P σ ∧ evalB b σ = false) c₂ Q := by
    have hPre : entails (fun σ => P σ ∧ evalB b σ = false) P := by
      intro σ h; exact h.left
    exact hoare_consequence hPre (by intro _ h; exact h) hElse
  have hThenPre : entails (fun σ => P σ ∧ evalB b σ = true) False := by
    intro σ h
    have hFalse := hGuard σ h.left
    exact (by simpa [hFalse] using h.right)
  have hThen : HoareTriple (fun σ => P σ ∧ evalB b σ = true) c₁ Q := by
    refine hoare_consequence hThenPre (by intro _ h; exact h) (hoare_false_pre c₁ Q)
  exact hoare_if hThen hElse'

@[simp] theorem entails_if_guard_true (Ptrue Pfalse : Assertion) (b : BExp) :
  entails
    (fun σ =>
      ((evalB b σ = true → Ptrue σ) ∧ (evalB b σ = false → Pfalse σ)) ∧
        evalB b σ = true)
    Ptrue := by
  intro σ h
  exact (h.left.left) h.right

@[simp] theorem entails_if_guard_false (Ptrue Pfalse : Assertion) (b : BExp) :
  entails
    (fun σ =>
      ((evalB b σ = true → Ptrue σ) ∧ (evalB b σ = false → Pfalse σ)) ∧
        evalB b σ = false)
    Pfalse := by
  intro σ h
  exact (h.left.right) h.right

open Lean Meta Elab Tactic

partial def deriveHoare (cmd post : Expr) : MetaM (Option (Expr × Expr)) := do
  let cmdWhnf ← whnf cmd
  if cmdWhnf.isConstOf ``IMP.Com.skip then
    let pre := post
    let proof := mkApp (mkConst ``IMP.hoare_skip) pre
    return some (pre, proof)
  else if cmdWhnf.isAppOfArity ``IMP.Com.assignNat 2 then
    let args := cmdWhnf.getAppArgs
    let x := args[0]!
    let a := args[1]!
    let pre := mkAppN (mkConst ``IMP.Assertion.preAssignNat) #[x, a, post]
    let proof := mkAppN (mkConst ``IMP.hoare_assignNat) #[post, x, a]
    return some (pre, proof)
  else if cmdWhnf.isAppOfArity ``IMP.Com.assignBool 2 then
    let args := cmdWhnf.getAppArgs
    let x := args[0]!
    let b := args[1]!
    let pre := mkAppN (mkConst ``IMP.Assertion.preAssignBool) #[x, b, post]
    let proof := mkAppN (mkConst ``IMP.hoare_assignBool) #[post, x, b]
    return some (pre, proof)
  else if cmdWhnf.isAppOfArity ``IMP.Com.assignArray 2 then
    let args := cmdWhnf.getAppArgs
    let x := args[0]!
    let arr := args[1]!
    let pre := mkAppN (mkConst ``IMP.Assertion.preAssignArray) #[x, arr, post]
    let proof := mkAppN (mkConst ``IMP.hoare_assignArray) #[post, x, arr]
    return some (pre, proof)
  else if cmdWhnf.isAppOfArity ``IMP.Com.seq 2 then
    let args := cmdWhnf.getAppArgs
    let c₁ := args[0]!
    let c₂ := args[1]!
    let some (mid, proof₂) ← deriveHoare c₂ post
      | return none
    let some (pre, proof₁) ← deriveHoare c₁ mid
      | return none
    let proof := mkAppN (mkConst ``IMP.hoare_seq) #[pre, mid, post, c₁, c₂, proof₁, proof₂]
    return some (pre, proof)
  else if cmdWhnf.isAppOfArity ``IMP.Com.ite 3 then
    let args := cmdWhnf.getAppArgs
    let b := args[0]!
    let c₁ := args[1]!
    let c₂ := args[2]!
    let some (preThen, proofThen) ← deriveHoare c₁ post
      | return none
    let some (preElse, proofElse) ← deriveHoare c₂ post
      | return none
    let stateTy := mkConst ``IMP.State
    let pre ← withLocalDeclD `σ stateTy fun σ => do
      let eval := mkAppN (mkConst ``IMP.evalB) #[b, σ]
      let eqTrue ← mkEq eval (mkConst ``Bool.true)
      let eqFalse ← mkEq eval (mkConst ``Bool.false)
      let preThenApp := mkApp preThen σ
      let preElseApp := mkApp preElse σ
      let impThen ← mkArrow eqTrue preThenApp
      let impElse ← mkArrow eqFalse preElseApp
      let andExpr := mkApp2 (mkConst ``And) impThen impElse
      mkLambdaFVars #[σ] andExpr
    let mkGuardedPre (val : Bool) : MetaM Expr := do
      withLocalDeclD `σ stateTy fun σ => do
        let preApp := mkApp pre σ
        let guardVal := if val then mkConst ``Bool.true else mkConst ``Bool.false
        let guardEq ← mkEq (mkAppN (mkConst ``IMP.evalB) #[b, σ]) guardVal
        let andExpr := mkApp2 (mkConst ``And) preApp guardEq
        mkLambdaFVars #[σ] andExpr
    let guardTruePre ← mkGuardedPre true
    let guardFalsePre ← mkGuardedPre false
    let entailsTrue := mkAppN (mkConst ``IMP.entails_if_guard_true) #[preThen, preElse, b]
    let entailsFalse := mkAppN (mkConst ``IMP.entails_if_guard_false) #[preThen, preElse, b]
    let entailsPost := mkApp (mkConst ``IMP.entails_refl) post
    let hoareConsequence := mkConst ``IMP.hoare_consequence
    let liftedThen := mkAppN hoareConsequence
      #[preThen, guardTruePre, post, post, c₁, entailsTrue, entailsPost, proofThen]
    let liftedElse := mkAppN hoareConsequence
      #[preElse, guardFalsePre, post, post, c₂, entailsFalse, entailsPost, proofElse]
    let hoareIf := mkConst ``IMP.hoare_if
    let proof := mkAppN hoareIf #[pre, post, b, c₁, c₂, liftedThen, liftedElse]
    return some (pre, proof)
  else
    return none

def mkGuardAssertion (b : Expr) (val : Bool) : MetaM Expr := do
  let stateTy := mkConst ``IMP.State
  withLocalDeclD `σ stateTy fun σ => do
    let eval := mkAppN (mkConst ``IMP.evalB) #[b, σ]
    let valExpr := if val then mkConst ``Bool.true else mkConst ``Bool.false
    let eq ← mkEq eval valExpr
    mkLambdaFVars #[σ] eq

def proveEntailsWithSmt (pre target : Expr) : TacticM (Option Expr) := do
  let ty := mkAppN (mkConst ``IMP.entails) #[pre, target]
  let goal ← mkFreshExprMVar ty
  let saved ← getGoals
  setGoals [goal.mvarId!]
  try
    evalTactic (← `(tactic|
      unfold IMP.entails;
      intro σ;
      intro hσ;
      simp [Assertion.preAssignNat, Assertion.preAssignBool, Assertion.preAssignArray] at hσ;
      simp [Assertion.preAssignNat, Assertion.preAssignBool, Assertion.preAssignArray];
      all_goals simp_smt))
    let proof ← instantiateMVars goal
    setGoals saved
    return some proof
  catch _ =>
    setGoals saved
    return none

def tryProveGuard (pre b : Expr) (val : Bool) : TacticM (Option Expr) := do
  let guard ← mkGuardAssertion b val
  proveEntailsWithSmt pre guard

/--
`hoare_step` analyzes the command in the current Hoare-logic goal and applies
the corresponding structural rule (`hoare_seq`, `hoare_if`, etc.). Repeating:
```
  repeat hoare_step
```
breaks the goal down to the generated side conditions (`entails` premises,
loop invariants, arithmetic facts) that can then be discharged with other
tactics.
-/
elab "hoare_step" : tactic => do
  withMainContext do
    let target ← getMainTarget
    if target.isAppOfArity ``IMP.entails 2 then
      evalTactic (← `(tactic|
        unfold IMP.entails;
        intro σ;
        intro hσ;
        simp [Assertion.preAssignNat, Assertion.preAssignBool, Assertion.preAssignArray];
        all_goals simp_smt))
      return
    match target with
    | Expr.forallE _ _ body _ =>
        match body with
        | Expr.forallE _ _ tail _ =>
            unless tail.isForall do
              evalTactic (← `(tactic|
                intro σ;
                intro hσ;
                simp [Assertion.preAssignNat, Assertion.preAssignBool, Assertion.preAssignArray];
                all_goals simp_smt))
              return
        | _ => pure ()
    | _ => pure ()
    let fn := Expr.getAppFn target
    unless fn.isConstOf ``IMP.HoareTriple do
      throwError "hoare_step: goal is not a HoareTriple"
    let args := Expr.getAppArgs target
    unless 3 ≤ args.size do
      throwError "hoare_step: malformed HoareTriple target"
    let cmdExpr := args[1]!
    let cmd ← whnf cmdExpr
    match cmd with
    | Expr.const ``IMP.Com.skip _ =>
        evalTactic (← `(tactic| apply hoare_skip))
    | Expr.app (Expr.app (Expr.const ``IMP.Com.assignNat _) _) _ =>
      evalTactic (← `(tactic|
        first
        | apply hoare_assignNat
        | apply hoare_assignNat_of_entails))
    | Expr.app (Expr.app (Expr.const ``IMP.Com.assignBool _) _) _ =>
      evalTactic (← `(tactic|
        first
        | apply hoare_assignBool
        | apply hoare_assignBool_of_entails))
    | Expr.app (Expr.app (Expr.const ``IMP.Com.assignArray _) _) _ =>
      evalTactic (← `(tactic|
        first
        | apply hoare_assignArray
        | apply hoare_assignArray_of_entails))
    | Expr.app (Expr.app (Expr.const ``IMP.Com.seq _) c₁) c₂ => do
        let P := args[0]!
        let Q := args[2]!
        match ← deriveHoare c₂ Q with
        | some (R, proof₂) => do
            let seqConst := mkConst ``IMP.hoare_seq
            let seqApp := mkAppN seqConst #[P, R, Q, c₁, c₂]
            let goals ← getGoals
            match goals with
            | [] => throwError "hoare_step: no goals to refine"
            | g :: gs => do
                let newGoals ← g.apply seqApp
                match newGoals with
                | g₁ :: g₂ :: rest => do
                    g₂.assign proof₂
                    replaceMainGoal (g₁ :: rest ++ gs)
                | _ => throwError "hoare_step: unexpected goal structure for hoare_seq"
        | none =>
            evalTactic (← `(tactic| refine hoare_seq ?_ ?_))
      | Expr.app (Expr.app (Expr.app (Expr.const ``IMP.Com.ite _) b) c₁) c₂ => do
        let P := args[0]!
        let Q := args[2]!
        if let some hTrue ← tryProveGuard P b true then
          let lemma := mkConst ``IMP.hoare_if_guard_true
          let applied := mkAppN lemma #[P, Q, b, c₁, c₂, hTrue]
          let goals ← getGoals
          match goals with
          | [] => throwError "hoare_step: no goals to refine"
          | g :: gs => do
              let newGoals ← g.apply applied
              replaceMainGoal (newGoals ++ gs)
        else if let some hFalse ← tryProveGuard P b false then
          let lemma := mkConst ``IMP.hoare_if_guard_false
          let applied := mkAppN lemma #[P, Q, b, c₁, c₂, hFalse]
          let goals ← getGoals
          match goals with
          | [] => throwError "hoare_step: no goals to refine"
          | g :: gs => do
              let newGoals ← g.apply applied
              replaceMainGoal (newGoals ++ gs)
        else
          evalTactic (← `(tactic| refine hoare_if ?_ ?_))
    | Expr.app (Expr.app (Expr.const ``IMP.Com.while _) _) _ =>
        evalTactic (← `(tactic| refine hoare_while ?_))
    | _ =>
        throwError "hoare_step: command is not a concrete IMP constructor"

end IMP

syntax (name := hoareTripleNotation) "{ " term " }=[ " term " ]=>{ " term " }" : term

macro_rules
  | `(hoareTripleNotation|{ $P }=[ $c ]=>{ $Q }) => `(IMP.HoareTriple $P $c $Q)

syntax (name := entailsNotation) "{ " term " }==>{ " term " }" : term
macro_rules
  | `(entailsNotation|{ $P }==>{ $Q }) => `(IMP.entails $P $Q)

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
  unfold writeGuard
  repeat hoare_step

theorem hoare_assign_true :
  { True }=[ "x" :=n (1: Nat); "y" :=n (2: Nat) ]=>{ "x" + "y" == (3: Nat) } := by
  classical
  repeat hoare_step

theorem hoare_assign_if_true :
  { True }=[ "x" :=n (1: Nat); "y" :=n (2: Nat);
    If ("x" + "y" == (3: Nat)) Then "z" :=n (0: Nat) Else "z" :=n (1: Nat)
  ]=>{ "z" == (0: Nat) } := by
  classical
  repeat hoare_step

theorem hoare_assign_if_false :
  { True }=[ "x" :=n (1: Nat); "y" :=n (2: Nat);
    If ("x" + "y" > (3: Nat)) Then "z" :=n (0: Nat) Else "z" :=n (1: Nat)
  ]=>{ "z" == (1: Nat) } := by
  classical
  repeat hoare_step

end IMP
