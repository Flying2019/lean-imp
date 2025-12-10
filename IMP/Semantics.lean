import IMP.Syntax

namespace IMP

@[simp] def safeIndex (arr : List Val) (i : Nat) : Val :=
    if h : i < arr.length then arr.get ⟨i, h⟩ else Val.nat 0

@[simp] def evalA : AExp → State → Nat
  | .nat n, _ => n
  | .var x, σ =>
      match σ x with
      | Val.nat n => n
      | _ => 0
  | .add a b, σ => evalA a σ + evalA b σ
  | .sub a b, σ => evalA a σ - evalA b σ
  | .mul a b, σ => evalA a σ * evalA b σ
  | .div a b, σ => evalA a σ / evalA b σ
  | .length x, σ =>
      match σ x with
      | Val.array arr => arr.length
      | _ => 0
  | .index x i, σ =>
      match σ x with
      | Val.array arr =>
          match safeIndex arr (evalA i σ) with
          | Val.nat n => n
          | _ => 0
      | _ => 0

@[simp] def evalB : BExp → State → Bool
  | .tt, _ => true
  | .ff, _ => false
  | .var x, σ =>
      match σ x with
      | Val.bool b => b
      | _ => false
  | .eq a b, σ => Nat.beq (evalA a σ) (evalA b σ)
  | .le a b, σ => Nat.ble (evalA a σ) (evalA b σ)
  | .lt a b, σ => Nat.blt (evalA a σ) (evalA b σ)
  | .ge a b, σ => ! Nat.blt (evalA a σ) (evalA b σ)
  | .gt a b, σ => ! Nat.ble (evalA a σ) (evalA b σ)
  | .and p q, σ => evalB p σ && evalB q σ
  | .or p q, σ => evalB p σ || evalB q σ
  | .not p, σ => ! evalB p σ

@[simp] def evalArray : ArrayExp → State → List Val
  | .var x, σ =>
      match σ x with
      | Val.array arr => arr
      | _ => []
  | .cons v arr, σ => v :: evalArray arr σ
  | .concat arr₁ arr₂, σ => evalArray arr₁ σ ++ evalArray arr₂ σ
  | .literal vs, _ => vs

inductive Eval : Com → State → State → Prop where
  | evalSkip (σ) :
      Eval .skip σ σ
  | evalAssignNat (σ x a n)
      (h : evalA a σ = n) :
      Eval (.assignNat x a) σ (σ.update x (.nat n))
  | evalAssignBool (σ x b bv)
      (h : evalB b σ = bv) :
      Eval (.assignBool x b) σ (σ.update x (.bool bv))
  | evalAssignArray (σ x arr arrv)
      (h : evalArray arr σ = arrv) :
      Eval (.assignArray x arr) σ (σ.update x (.array arrv))
  | evalSeq (c₁ c₂ σ₁ σ₂ σ₃)
      (h₁ : Eval c₁ σ₁ σ₂)
      (h₂ : Eval c₂ σ₂ σ₃) :
      Eval (.seq c₁ c₂) σ₁ σ₃
  | evalIfTrue (b c₁ c₂ σ₁ σ₂)
      (hb : evalB b σ₁ = true)
      (h₁ : Eval c₁ σ₁ σ₂) :
      Eval (.ite b c₁ c₂) σ₁ σ₂
  | evalIfFalse (b c₁ c₂ σ₁ σ₂)
      (hb : evalB b σ₁ = false)
      (h₂ : Eval c₂ σ₁ σ₂) :
      Eval (.ite b c₁ c₂) σ₁ σ₂
  | evalWhileFalse (b c σ)
      (hb : evalB b σ = false) :
      Eval (.while b c) σ σ
  | evalWhileTrue (b c σ₁ σ₂ σ₃)
      (hb : evalB b σ₁ = true)
      (h₁ : Eval c σ₁ σ₂)
      (h₂ : Eval (.while b c) σ₂ σ₃) :
      Eval (.while b c) σ₁ σ₃

end IMP
