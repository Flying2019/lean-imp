import IMP.Syntax

namespace IMPNotation

open IMP

scoped infixl:70 " + " => AExp.add
scoped infixl:70 " - " => AExp.sub
scoped infixl:80 " * " => AExp.mul
scoped infixl:80 " / " => AExp.div
scoped infix:60 " >= " => BExp.ge
scoped infix:60 " > " => BExp.gt
scoped infix:60 " <= " => BExp.le
scoped infix:60 " < " => BExp.lt
scoped infix:60 " == " => BExp.eq
scoped infixl:55 " && " => BExp.and
scoped infixl:55 " || " => BExp.or
scoped prefix:60 "!" => BExp.not
scoped notation "BTrue" => BExp.tt
scoped notation "BFalse" => BExp.ff

scoped notation "len(" x ")" => AExp.length x
scoped notation x "[" i "]" => AExp.index x i
scoped infixr:67 " :: " => ArrayExp.cons
scoped infixl:65 " + " => ArrayExp.concat
scoped notation "[" vs "]" => ArrayExp.literal [vs]
scoped notation "[]" => ArrayExp.literal []

scoped infix:50 " :=n " => Com.assignNat
scoped infix:50 " :=b " => Com.assignBool
scoped infix:50 " :=a " => Com.assignArray
scoped notation:50 c₁ " ; " c₂ => Com.seq c₁ c₂
scoped notation "skip" => Com.skip
scoped notation "If " b " Then " c₁ " Else " c₂ => Com.ite b c₁ c₂
scoped notation "While " b " Do " c " Done" => Com.while b c

end IMPNotation

namespace IMP

instance : Coe String AExp where
  coe x := AExp.var x

instance : Coe String BExp where
  coe x := BExp.var x

instance : Coe String ArrayExp where
  coe x := ArrayExp.var x

instance : Coe Nat AExp where
  coe n := AExp.nat n

instance instOfNatAExp (n : Nat) : OfNat AExp n where
  ofNat := AExp.nat n

end IMP
