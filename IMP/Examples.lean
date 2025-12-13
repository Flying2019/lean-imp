import IMP.Automation
import IMP.Typing

namespace IMP

open scoped IMPNotation

def testA : AExp :=
  (("A" + (5 : Nat) * "B") + ("A" - (10 : Nat) / "C"))

def testArrayLength : AExp := len("arr")

def testArrayIndex : AExp := "arr"[(5 : Nat)]

notation "test" => If BTrue Then skip Else skip

def testCom : Com :=
  "x" :=b BFalse;
  "y" :=n (10 : Nat);
  "z" :=n "x" + "y" * (2 : Nat);
  If ("z" >= (20 : Nat)) Then ("x" :=b BTrue) Else ("x" :=b BFalse);
  While !"x" Do
    "y" :=n ("y" - (1 : Nat)) + (2 : Nat);
    skip
  Done

-- Small arithmetic program
def testRun : Com :=
  "x" :=n (0 : Nat);
  "y" :=n (2 : Nat);
  If ("x" < "y") Then
    "x" :=n "x" + (1 : Nat)
  Else
    "y" :=n "y" + (1 : Nat)

@[simp] def testRunFinal : State :=
  ((State.empty.update "x" (Val.nat 1)).update "y" (Val.nat 2))

def testRunGoal : Prop :=
  Eval testRun State.empty testRunFinal

-- Proved with automated big-step reasoning and SMT for arithmetic facts.
theorem testRunCorrect : testRunGoal := by
  classical
  unfold testRunGoal testRun testRunFinal
  let σ₁ := State.empty.update "x" (Val.nat 0)
  let σ₂ := σ₁.update "y" (Val.nat 2)
  have hAssignX : Eval ("x" :=n (0 : Nat)) State.empty σ₁ := by
    apply Eval.evalAssignNat
    simp [evalA]
  have hAssignY : Eval ("y" :=n (2 : Nat)) σ₁ σ₂ := by
    apply Eval.evalAssignNat
    simp [evalA]
  have hCond : evalB ("x" < "y") σ₂ = true := by
    simp [σ₁, σ₂, evalB, evalA, State.update]
  have hBody : Eval ("x" :=n "x" + (1 : Nat)) σ₂ (σ₂.update "x" (Val.nat 1)) := by
    apply Eval.evalAssignNat
    simp [σ₁, σ₂, evalA, State.update]
  have hIf :
      Eval (If ("x" < "y") Then ("x" :=n "x" + (1 : Nat)) Else ("y" :=n "y" + (1 : Nat)))
        σ₂ (σ₂.update "x" (Val.nat 1)) :=
    by
      apply Eval.evalIfTrue
      · exact hCond
      · exact hBody
  have hxOrder : σ₂.update "x" (Val.nat 1) = testRunFinal := by
    simp [σ₁, σ₂, testRunFinal, State.update_shadow, State.update_same]
  have hSeq₂ :
      Eval ("y" :=n (2 : Nat);
            If ("x" < "y") Then ("x" :=n "x" + (1 : Nat)) Else ("y" :=n "y" + (1 : Nat)))
        σ₁ testRunFinal := by
    apply Eval.evalSeq
    · exact hAssignY
    · simpa [hxOrder] using hIf
  have hSeq :
      Eval ("x" :=n (0 : Nat);
            ("y" :=n (2 : Nat);
              If ("x" < "y") Then ("x" :=n "x" + (1 : Nat)) Else ("y" :=n "y" + (1 : Nat))))
        State.empty testRunFinal :=
    by
      apply Eval.evalSeq
      · exact hAssignX
      · exact hSeq₂
  simpa [σ₁, σ₂]

-- Array-centric program
@[simp] def arrInit : List Val := [Val.nat 1, Val.nat 2, Val.nat 3]
@[simp] def arrExtended : List Val := Val.nat 0 :: arrInit
@[simp] def arrTail : List Val := [Val.nat 4, Val.nat 5]
@[simp] def arrFinal : List Val := arrExtended ++ arrTail

@[simp] def testArrayCom : Com :=
  "arr" :=a Val.nat 1 :: Val.nat 2 :: Val.nat 3 :: [];
  "x" :=n len("arr");
  "y" :=n "arr"[(0 : Nat)];
  "arr" :=a (Val.nat 0) :: "arr";
  "arr1" :=a [Val.nat 4] + [Val.nat 5];
  "arr" :=a "arr" + "arr1"

@[simp] def testArrayFinal : State :=
  let σ₁ := State.empty.update "arr" (Val.array arrInit)
  let σ₂ := σ₁.update "x" (Val.nat arrInit.length)
  let σ₃ := σ₂.update "y" (Val.nat 1)
  let σ₄ := σ₃.update "arr" (Val.array arrExtended)
  let σ₅ := σ₄.update "arr1" (Val.array arrTail)
  σ₅.update "arr" (Val.array arrFinal)

def testArrayGoal : Prop :=
  Eval testArrayCom State.empty testArrayFinal

-- Uses the same automation to reason about arrays and arithmetic.
theorem testArrayCorrect : testArrayGoal := by
  unfold testArrayGoal testArrayCom testArrayFinal
  repeat auto_eval
  all_goals
    first
      | simp [State.update, evalA, evalB, evalArray, safeIndex]
      | simp_smt

-- Derived property about the resulting array value.
theorem arrayHasSixElements :
    testArrayGoal ∧
    (testArrayFinal "arr" = Val.array arrFinal) ∧
    (arrFinal.length = 6) := by
  refine ⟨testArrayCorrect, ?_, ?_⟩
  · simp [testArrayFinal]
  · simp [arrFinal, arrExtended, arrInit, arrTail]

end IMP
