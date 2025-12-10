namespace IMP

inductive Ty where
  | nat : Ty
  | bool : Ty
  | array : Ty
deriving Repr, BEq

inductive Val where
  | nat : Nat → Val
  | bool : Bool → Val
  | array : List Val → Val
deriving Repr, BEq

abbrev Env := String → Ty
abbrev State := String → Val

namespace State

open Classical

@[simp] def empty : State := fun _ => Val.nat 0

@[simp] def update (σ : State) (x : String) (v : Val) : State :=
  fun y => if y = x then v else σ y

@[simp] theorem update_eq (σ : State) (x : String) (v : Val) :
    (σ.update x v) x = v := by
  simp [update]

@[simp] theorem update_neq (σ : State) (x y : String) (v : Val)
    (h : x ≠ y) :
    (σ.update x v) y = σ y := by
  have hyx : y ≠ x := Ne.symm h
  simp [update, hyx]

@[simp] theorem update_shadow (σ : State) (x y : String) (v₁ v₂ : Val)
    (hxy : x ≠ y) :
    (σ.update x v₁).update y v₂ = (σ.update y v₂).update x v₁ := by
  classical
  funext z
  by_cases hxz : z = x
  · simp [State.update, hxz, hxy]
  · have hxz' : z ≠ x := hxz
    by_cases hyz : z = y
    · have hyx : y ≠ x := by
        intro h
        have hzx : z = x := by simpa [hyz] using h
        exact hxz' hzx
      simp [State.update, hyz, hyx]
    · have hyz' : z ≠ y := hyz
      simp [State.update, hxz', hyz']

@[simp] theorem update_same (σ : State) (x : String) (v₁ v₂ : Val) :
    (σ.update x v₁).update x v₂ = σ.update x v₂ := by
  funext y
  by_cases hyx : y = x <;> simp [State.update, hyx]

end State

def not_eq_neq {a b : String} : ¬ (a = b) → a ≠ b := by
  intro h h'
  exact h h'

inductive AExp where
  | nat : Nat → AExp
  | var : String → AExp
  | add : AExp → AExp → AExp
  | sub : AExp → AExp → AExp
  | mul : AExp → AExp → AExp
  | div : AExp → AExp → AExp
  | length : String → AExp
  | index : String → AExp → AExp
deriving Repr

inductive BExp where
  | tt : BExp
  | ff : BExp
  | var : String → BExp
  | eq : AExp → AExp → BExp
  | le : AExp → AExp → BExp
  | lt : AExp → AExp → BExp
  | ge : AExp → AExp → BExp
  | gt : AExp → AExp → BExp
  | and : BExp → BExp → BExp
  | or : BExp → BExp → BExp
  | not : BExp → BExp
deriving Repr

inductive ArrayExp where
  | var : String → ArrayExp
  | cons : Val → ArrayExp → ArrayExp
  | concat : ArrayExp → ArrayExp → ArrayExp
  | literal : List Val → ArrayExp
deriving Repr

inductive Com where
  | skip : Com
  | assignNat : String → AExp → Com
  | assignBool : String → BExp → Com
  | assignArray : String → ArrayExp → Com
  | seq : Com → Com → Com
  | ite : BExp → Com → Com → Com
  | while : BExp → Com → Com
deriving Repr

end IMP
