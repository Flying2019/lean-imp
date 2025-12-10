import IMP.Syntax

open IMP

inductive IMP.AExpHasType : Env → AExp → Prop where
  | nat {Γ : Env} {n : Nat} :
      IMP.AExpHasType Γ (.nat n)
  | var {Γ : Env} {x : String} :
      Γ x = Ty.nat →
      IMP.AExpHasType Γ (.var x)
  | add {Γ : Env} {a b : AExp} :
      IMP.AExpHasType Γ a → IMP.AExpHasType Γ b →
      IMP.AExpHasType Γ (.add a b)
  | sub {Γ : Env} {a b : AExp} :
      IMP.AExpHasType Γ a → IMP.AExpHasType Γ b →
      IMP.AExpHasType Γ (.sub a b)
  | mul {Γ : Env} {a b : AExp} :
      IMP.AExpHasType Γ a → IMP.AExpHasType Γ b →
      IMP.AExpHasType Γ (.mul a b)
  | div {Γ : Env} {a b : AExp} :
      IMP.AExpHasType Γ a → IMP.AExpHasType Γ b →
      IMP.AExpHasType Γ (.div a b)
  | length {Γ : Env} {x : String} :
      Γ x = Ty.array →
      IMP.AExpHasType Γ (.length x)
  | index {Γ : Env} {x : String} {i : AExp} :
      Γ x = Ty.array → IMP.AExpHasType Γ i →
      IMP.AExpHasType Γ (.index x i)
inductive IMP.BExpHasType : Env → BExp → Prop where
  | tt {Γ : Env} :
      IMP.BExpHasType Γ .tt
  | ff {Γ : Env} :
      IMP.BExpHasType Γ .ff
  | var {Γ : Env} {x : String} :
      Γ x = Ty.bool →
      IMP.BExpHasType Γ (.var x)
  | eq {Γ : Env} {a b : AExp} :
      IMP.AExpHasType Γ a → IMP.AExpHasType Γ b →
      IMP.BExpHasType Γ (.eq a b)
  | le {Γ : Env} {a b : AExp} :
      IMP.AExpHasType Γ a → IMP.AExpHasType Γ b →
      IMP.BExpHasType Γ (.le a b)
  | lt {Γ : Env} {a b : AExp} :
      IMP.AExpHasType Γ a → IMP.AExpHasType Γ b →
      IMP.BExpHasType Γ (.lt a b)
  | ge {Γ : Env} {a b : AExp} :
      IMP.AExpHasType Γ a → IMP.AExpHasType Γ b →
      IMP.BExpHasType Γ (.ge a b)
  | gt {Γ : Env} {a b : AExp} :
      IMP.AExpHasType Γ a → IMP.AExpHasType Γ b →
      IMP.BExpHasType Γ (.gt a b)
  | and {Γ : Env} {p q : BExp} :
      IMP.BExpHasType Γ p → IMP.BExpHasType Γ q →
      IMP.BExpHasType Γ (.and p q)
  | or {Γ : Env} {p q : BExp} :
      IMP.BExpHasType Γ p → IMP.BExpHasType Γ q →
      IMP.BExpHasType Γ (.or p q)
  | not {Γ : Env} {p : BExp} :
      IMP.BExpHasType Γ p →
      IMP.BExpHasType Γ (.not p)

inductive IMP.ArrayExpHasType : Env → ArrayExp → Prop where
  | var {Γ : Env} {x : String} :
      Γ x = Ty.array →
      IMP.ArrayExpHasType Γ (.var x)
  | cons {Γ : Env} {v : Val} {arr : ArrayExp} :
      IMP.ArrayExpHasType Γ arr →
      IMP.ArrayExpHasType Γ (.cons v arr)
  | concat {Γ : Env} {arr₁ arr₂ : ArrayExp} :
      IMP.ArrayExpHasType Γ arr₁ → IMP.ArrayExpHasType Γ arr₂ →
      IMP.ArrayExpHasType Γ (.concat arr₁ arr₂)
  | literal {Γ : Env} {vs : List Val} :
      IMP.ArrayExpHasType Γ (.literal vs)

inductive IMP.ComHasType : Env → Com → Prop where
  | skip {Γ : Env} :
      IMP.ComHasType Γ .skip
  | assignNat {Γ : Env} {x : String} {a : AExp} :
      Γ x = Ty.nat → IMP.AExpHasType Γ a →
      IMP.ComHasType Γ (.assignNat x a)
  | assignBool {Γ : Env} {x : String} {b : BExp} :
      Γ x = Ty.bool → IMP.BExpHasType Γ b →
      IMP.ComHasType Γ (.assignBool x b)
  | assignArray {Γ : Env} {x : String} {arr : ArrayExp} :
      Γ x = Ty.array → IMP.ArrayExpHasType Γ arr →
      IMP.ComHasType Γ (.assignArray x arr)
  | seq {Γ : Env} {c₁ c₂ : Com} :
      IMP.ComHasType Γ c₁ → IMP.ComHasType Γ c₂ →
      IMP.ComHasType Γ (.seq c₁ c₂)
  | ite {Γ : Env} {b : BExp} {c₁ c₂ : Com} :
      IMP.BExpHasType Γ b →
      IMP.ComHasType Γ c₁ → IMP.ComHasType Γ c₂ →
      IMP.ComHasType Γ (.ite b c₁ c₂)
  | while {Γ : Env} {b : BExp} {c : Com} :
      IMP.BExpHasType Γ b → IMP.ComHasType Γ c →
      IMP.ComHasType Γ (.while b c)
