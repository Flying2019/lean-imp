import Lean.Expr
import Lean.Elab.Tactic.Omega
namespace IMP

inductive Ty where
  | nat : Ty
  | bool : Ty
  | array : Ty
deriving Repr, BEq

inductive Val where
  | nat  : Nat → Val
  | bool : Bool → Val
  | array : List Val → Val
deriving Repr, BEq

def Env := String → Ty
def State := String → Val

def State.empty : State :=
  fun _ => Val.nat 0

def State.update (σ : State) (x : String) (v : Val) : State :=
  fun y => if y = x then v else σ y

theorem State.update_eq (σ : State) (x : String) (v : Val) :
    (σ.update x v) x = v := by
  simp [State.update]

theorem State.update_neq (σ : State) (x y : String) (v : Val)
    (h : x ≠ y) :
    (σ.update x v) y = σ y := by
  simp [State.update]
  intro h1
  rw [h1] at h
  contradiction

theorem not_eq_neq {a b : String} : ¬ (a = b) → a ≠ b := by
  intro h1 h2
  rw [h2] at h1
  contradiction

theorem State.update_shadow (σ : State) (x y : String) (v1 v2 : Val)
    (h : x ≠ y) :
    (σ.update x v1).update y v2 = (σ.update y v2).update x v1 := by
  funext z
  by_cases hxz : z = x
  · simp_all
    rw [State.update_eq]
    rw [State.update_neq _ _ _ v2 (Ne.symm h)]
    rw [State.update_eq]
  · by_cases hyz : z = y
    · simp_all
      rw [State.update_eq]
      rw [State.update_neq _ _ _ v1 h]
      rw [State.update_eq]
    · simp_all
      rw [State.update_neq _ x z v1 (Ne.symm (not_eq_neq hxz))]
      rw [State.update_neq _ y z v2 (Ne.symm (not_eq_neq hyz))]
      rw [State.update_neq _ x z v1 (Ne.symm (not_eq_neq hxz))]
      rw [State.update_neq _ y z v2 (Ne.symm (not_eq_neq hyz))]

theorem State.update_same (σ : State) (x : String) (v1 : Val) (v2 : Val) :
    (σ.update x v1).update x v2 = σ.update x v2 := by
  funext y
  by_cases h : y = x
  · simp_all
    rw [State.update_eq]
    rw [State.update_eq]
  · repeat rw [State.update_neq _ _ _ v2 (Ne.symm (not_eq_neq h))]
    rw [State.update_neq _ _ _ v1 (Ne.symm (not_eq_neq h))]

inductive AExp where
  | nat  : Nat → AExp
  | var  : String → AExp
  | add  : AExp → AExp → AExp
  | sub  : AExp → AExp → AExp
  | mul  : AExp → AExp → AExp
  | div  : AExp → AExp → AExp
  | length : String → AExp
  | index : String → AExp → AExp
deriving Repr

inductive BExp where
  | tt   : BExp
  | ff   : BExp
  | var  : String → BExp
  | eq   : AExp → AExp → BExp
  | le   : AExp → AExp → BExp
  | lt   : AExp → AExp → BExp
  | ge   : AExp → AExp → BExp
  | gt   : AExp → AExp → BExp
  | and  : BExp → BExp → BExp
  | or   : BExp → BExp → BExp
  | not  : BExp → BExp
deriving Repr

inductive ArrayExp where
  | var : String → ArrayExp
  | cons : Val → ArrayExp → ArrayExp
  | concat : ArrayExp → ArrayExp → ArrayExp
  | literal : List Val → ArrayExp
deriving Repr

inductive AExpHasType : Env → AExp → Prop
  | nat {Γ n} :
      AExpHasType Γ (.nat n)
  | var {Γ x} :
      Γ x = Ty.nat →
      AExpHasType Γ (.var x)
  | add {Γ a b} :
      AExpHasType Γ a → AExpHasType Γ b →
      AExpHasType Γ (.add a b)
  | sub {Γ a b} :
      AExpHasType Γ a → AExpHasType Γ b →
      AExpHasType Γ (.sub a b)
  | mul {Γ a b} :
      AExpHasType Γ a → AExpHasType Γ b →
      AExpHasType Γ (.mul a b)
  | div {Γ a b} :
      AExpHasType Γ a → AExpHasType Γ b →
      AExpHasType Γ (.div a b)
  | length {Γ x} :
      Γ x = Ty.array →
      AExpHasType Γ (.length x)
  | index {Γ x i} :
      Γ x = Ty.array → AExpHasType Γ i →
      AExpHasType Γ (.index x i)

inductive BExpHasType : Env → BExp → Prop
  | tt {Γ} :
      BExpHasType Γ .tt
  | ff {Γ} :
      BExpHasType Γ .ff
  | var {Γ x} :
      Γ x = Ty.bool →
      BExpHasType Γ (.var x)
  | eq {Γ a b} :
      AExpHasType Γ a → AExpHasType Γ b →
      BExpHasType Γ (.eq a b)
  | le {Γ a b} :
      AExpHasType Γ a → AExpHasType Γ b →
      BExpHasType Γ (.le a b)
  | lt {Γ a b} :
      AExpHasType Γ a → AExpHasType Γ b →
      BExpHasType Γ (.lt a b)
  | ge {Γ a b} :
      AExpHasType Γ a → AExpHasType Γ b →
      BExpHasType Γ (.ge a b)
  | gt {Γ a b} :
      AExpHasType Γ a → AExpHasType Γ b →
      BExpHasType Γ (.gt a b)
  | and {Γ p q} :
      BExpHasType Γ p → BExpHasType Γ q →
      BExpHasType Γ (.and p q)
  | or {Γ p q} :
      BExpHasType Γ p → BExpHasType Γ q →
      BExpHasType Γ (.or p q)
  | not {Γ p} :
      BExpHasType Γ p →
      BExpHasType Γ (.not p)

inductive ArrayExpHasType : Env → ArrayExp → Prop
  | var {Γ x} :
      Γ x = Ty.array →
      ArrayExpHasType Γ (.var x)
  | cons {Γ v arr} :
      ArrayExpHasType Γ arr →
      ArrayExpHasType Γ (.cons v arr)
  | concat {Γ arr1 arr2} :
      ArrayExpHasType Γ arr1 → ArrayExpHasType Γ arr2 →
      ArrayExpHasType Γ (.concat arr1 arr2)
  | literal {Γ vs} :
      ArrayExpHasType Γ (.literal vs)

inductive Com where
  | skip : Com
  | assignNat : String → AExp → Com
  | assignBool : String → BExp → Com
  | assignArray : String → ArrayExp → Com
  | seq : Com → Com → Com
  | ite : BExp → Com → Com → Com
  | while : BExp → Com → Com
deriving Repr

inductive ComHasType : Env → Com → Prop
  | skip {Γ} :
      ComHasType Γ .skip
  | assignNat {Γ x a} :
      Γ x = Ty.nat →
      AExpHasType Γ a →
      ComHasType Γ (.assignNat x a)
  | assignBool {Γ x b} :
      Γ x = Ty.bool →
      BExpHasType Γ b →
      ComHasType Γ (.assignBool x b)
  | assignArray {Γ x arr} :
      Γ x = Ty.array →
      ArrayExpHasType Γ arr →
      ComHasType Γ (.assignArray x arr)
  | seq {Γ c1 c2} :
      ComHasType Γ c1 →
      ComHasType Γ c2 →
      ComHasType Γ (.seq c1 c2)
  | ite {Γ b c1 c2} :
      BExpHasType Γ b →
      ComHasType Γ c1 →
      ComHasType Γ c2 →
      ComHasType Γ (.ite b c1 c2)
  | while {Γ b c} :
      BExpHasType Γ b →
      ComHasType Γ c →
      ComHasType Γ (.while b c)

def safeIndex (arr : List Val) (i : Nat) : Val :=
  if h : i < arr.length then
    arr.get ⟨i, h⟩
  else
    Val.nat 0

def evalA : AExp → State → Nat
  | .nat n, _ => n
  | .var x, σ => match σ x with
      | Val.nat n => n
      | _ => 0
  | .add a b, σ => evalA a σ + evalA b σ
  | .sub a b, σ => evalA a σ - evalA b σ
  | .mul a b, σ => evalA a σ * evalA b σ
  | .div a b, σ => evalA a σ / evalA b σ
  | .length x, σ => match σ x with
      | Val.array arr => arr.length
      | _ => 0
  | .index x i, σ => match σ x with
      | Val.array arr =>
        match safeIndex arr (evalA i σ) with
        | Val.nat n => n
        | _ => 0
      | _ => 0

def evalB : BExp → State → Bool
  | .tt, _ => true
  | .ff, _ => false
  | .var x, σ => match σ x with
      | Val.bool b => b
      | _ => false
  | .eq a b, σ => Nat.beq (evalA a σ) (evalA b σ)
  | .le a b, σ => Nat.ble (evalA a σ) (evalA b σ)
  | .lt a b, σ => Nat.blt (evalA a σ) (evalA b σ)
  | .ge a b, σ => ! Nat.blt (evalA a σ) (evalA b σ)
  | .gt a b, σ => ! Nat.ble (evalA a σ) (evalA b σ)
  | .and p q, σ => evalB p σ && evalB q σ
  | .or  p q, σ => evalB p σ || evalB q σ
  | .not p, σ => ! evalB p σ

def evalArray : ArrayExp → State → List Val
  | .var x, σ => match σ x with
      | Val.array arr => arr
      | _ => []
  | .cons v arr, σ => v :: evalArray arr σ
  | .concat arr1 arr2, σ => evalArray arr1 σ ++ evalArray arr2 σ
  | .literal vs, _ => vs

inductive Eval : Com → State → State → Prop
  | evalSkip (σ) :
      Eval .skip σ σ
  | evalAssignNat (σ x a n) :
      evalA a σ = n →
      Eval (.assignNat x a) σ (σ.update x (.nat n))
  | evalAssignBool (σ x b bv) :
      evalB b σ = bv →
      Eval (.assignBool x b) σ (σ.update x (.bool bv))
  | evalAssignArray (σ x arr arrv) :
      evalArray arr σ = arrv →
      Eval (.assignArray x arr) σ (σ.update x (.array arrv))
  | evalSeq (c1 c2 σ₁ σ₂ σ₃)
      (h1 : Eval c1 σ₁ σ₂)
      (h2 : Eval c2 σ₂ σ₃) :
      Eval (.seq c1 c2) σ₁ σ₃
  | evalIfTrue (b c1 c2 σ₁ σ₂)
      (hb : evalB b σ₁ = true)
      (h1 : Eval c1 σ₁ σ₂) :
      Eval (.ite b c1 c2) σ₁ σ₂
  | evalIfFalse (b c1 c2 σ₁ σ₂)
      (hb : evalB b σ₁ = false)
      (h2 : Eval c2 σ₁ σ₂) :
      Eval (.ite b c1 c2) σ₁ σ₂
  | evalWhileFalse (b c σ)
      (hb : evalB b σ = false) :
      Eval (.while b c) σ σ
  | evalWhileTrue (b c σ₁ σ₂ σ₃)
      (hb : evalB b σ₁ = true)
      (h1 : Eval c σ₁ σ₂)
      (h2 : Eval (.while b c) σ₂ σ₃) :
      Eval (.while b c) σ₁ σ₃

declare_syntax_cat Com
declare_syntax_cat BExp
declare_syntax_cat AExp
declare_syntax_cat ArrayExp

-- Expr notations
infixl:70 " + " => AExp.add
infixl:70 " - " => AExp.sub
infixl:80 " * " => AExp.mul
infixl:80 " / " => AExp.div
infix:60 " >= " => BExp.ge
infix:60 " > " => BExp.gt
infix:60 " <= " => BExp.le
infix:60 " < " => BExp.lt
infix:60 " == " => BExp.eq
infixl:55 " && " => BExp.and
infixl:55 " || " => BExp.or
prefix:60 "!" => BExp.not

-- Array notations
notation "|" x "|" => AExp.length x
notation x "[" i "]" => AExp.index x i
infixr:67 " :: " => ArrayExp.cons
infixl:65 " + " => ArrayExp.concat
notation "[" vs "]" => ArrayExp.literal [vs]
notation "[]" => ArrayExp.literal []

-- Commands notations
infix:50 " :=n " => Com.assignNat
infix:50 " :=b " => Com.assignBool
infix:50 " :=a " => Com.assignArray

-- variables
instance : Coe String AExp where
  coe x := AExp.var x
instance : Coe String BExp where
  coe x := BExp.var x
instance : Coe String ArrayExp where
  coe x := ArrayExp.var x

macro_rules
  | `( A ) => `("A")
  | `( B ) => `("B")
  | `( C ) => `("C")
  | `( x ) => `("x")
  | `( y ) => `("y")
  | `( z ) => `("z")
  | `( arr ) => `("arr")
  | `( arr1 ) => `("arr1")
  | `( arr2 ) => `("arr2")

-- arithmetic expressions
instance : Coe Nat AExp where
  coe n := AExp.nat n

def testA := (((A + (5: Nat) * B) + (A - (10: Nat) / C)) : AExp)

-- Array length and indexing examples
def testArrayLength := |arr|
def testArrayIndex := arr[(5: Nat)]

-- boolean literals
notation "True" => BExp.tt
notation "False" => BExp.ff

-- Commands notations
infixl:25 " ; " => Com.seq
notation "skip" => Com.skip
notation "If " b " Then " c1 " Else " c2 =>
  Com.ite b c1 c2

def test := If True Then skip Else skip
#check test

notation "While " b " Do " c " Done" =>
  Com.while b c

def testCom :=
  x :=b False;
  y :=n (10: Nat);
  z :=n x + y * (2: Nat);
  If (z >= (20: Nat)) Then (x :=b True) Else (x :=b False);
  While !x Do
    y :=n (y - (1: Nat)) + (2: Nat);
    skip
  Done

-- Array operation examples
def testArrayCom :=
  arr :=a Val.nat 1 :: Val.nat 2 :: Val.nat 3 :: [];
  x :=n |arr|;
  y :=n arr[(0: Nat)];
  arr :=a (Val.nat 0) :: arr;
  arr1 :=a [Val.nat 4] + [Val.nat 5];
  arr :=a arr + arr1

def testRun :=
  x :=n (0: Nat);
  y :=n (2: Nat);
  If (x < y) Then
    x :=n x + (1: Nat)
  Else
    y :=n y + (1: Nat)


def testRunTest :=
  Eval testRun State.empty ((State.empty.update "x" (Val.nat 1)).update "y" (Val.nat 2))

macro "auto_eval" : tactic =>
  `(tactic|
    (first
    | constructor
    | apply Eval.evalAssignNat
    | apply Eval.evalSeq
    | apply Eval.evalIfTrue
    | apply Eval.evalIfFalse
    | simp [evalA, evalB, State.update]
    | apply State.update_eq
    | apply State.update_neq
    | apply State.update_shadow
    | apply State.update_same
    | solve_by_elim
    | omega
    | rfl))

-- Proof of testRunTest
theorem testRunCorrect : testRunTest := by
  -- 展开定义并逐步构建证明
  unfold testRunTest
  unfold testRun
  repeat auto_eval
  have h1 : evalA (x + (1: Nat)) ((State.empty.update x (Val.nat 0)).update y (Val.nat 2)) = 1 := by
    simp [evalA, State.update]
  have h : Eval (x :=n x + (1: Nat)) ((State.empty.update x (Val.nat 0)).update y (Val.nat 2)) (((State.empty.update x (Val.nat 0)).update y (Val.nat 2)).update x (Val.nat 1)) := by
    auto_eval
    exact h1
  rw [State.update_shadow] at h
  rw [State.update_same] at h
  rw [State.update_shadow _ _ _ (Val.nat 2) (Val.nat 0)] at h
  rw [State.update_shadow _ _ _ (Val.nat 2) (Val.nat 1)] at h
  exact h
  repeat auto_eval

end IMP
