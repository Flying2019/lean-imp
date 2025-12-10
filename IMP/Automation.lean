import IMP.Semantics
import IMP.Notation
import Lean.Elab.Tactic.Omega
import Smt

namespace IMP

open scoped IMPNotation
open Lean Elab Tactic

macro "auto_eval" : tactic =>
  `(tactic|
    (first
      | constructor
      | apply Eval.evalAssignNat
      | apply Eval.evalAssignBool
      | apply Eval.evalAssignArray
      | apply Eval.evalSeq
      | apply Eval.evalIfTrue
      | apply Eval.evalIfFalse
      | apply Eval.evalWhileTrue
      | apply Eval.evalWhileFalse
      | simp [State.update, evalA, evalB, evalArray]
      | solve_by_elim
      | omega
      | rfl))

macro "simp_smt" : tactic =>
  `(tactic|
    (simp [State.update, evalA, evalB, evalArray] <;> smt))

syntax (name := autoImp) "auto_imp" : tactic

@[tactic autoImp] def evalAutoImpl : Tactic := fun stx =>
  withMainContext do
    evalTactic (← `(tactic|
      (first
        | auto_eval
        | simp_smt
        | simp [State.update, evalA, evalB, evalArray]
        | smt)))

end IMP
