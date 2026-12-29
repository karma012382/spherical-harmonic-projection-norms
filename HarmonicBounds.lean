prelude
import Init.Data.Nat.Basic
import Init.Data.List.Basic
import Init.Tactics

/- Natural numerators only. The variable in each polynomial identity is
   nonnegative. All denominators are cleared in the manuscript. -/
namespace HarmonicBounds
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

theorem rightDist (a b c : Nat) : (a+b)*c = a*c+b*c := by
  rw [Nat.mul_comm (a+b), Nat.mul_add,Nat.mul_comm c a,Nat.mul_comm c b]

theorem assoc (a b c : Nat) : a*b*c = a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    change a*b*c+a*b = a*(b*c+b)
    rw [ih,Nat.mul_add]

def ev (x : Nat) : List Nat → Nat
  | [] => 0
  | a :: p => a + x * ev x p

def plus : List Nat → List Nat → List Nat
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a+b) :: plus p q

def times (a : Nat) : List Nat → List Nat
  | [] => []
  | b :: q => (a*b) :: times a q

def conv : List Nat → List Nat → List Nat
  | [], _ => []
  | a :: p, q => plus (times a q) (0 :: conv p q)

theorem addEv (x : Nat) (p q : List Nat) :
    ev x (plus p q) = ev x p + ev x q := by
  induction p generalizing q with
  | nil => exact (Nat.zero_add _).symm
  | cons a p ih =>
    cases q with
    | nil => rfl
    | cons b q =>
      change (a+b)+x*ev x (plus p q) = (a+x*ev x p)+(b+x*ev x q)
      rw [ih, Nat.mul_add, Nat.add_assoc, ← Nat.add_assoc b,
        Nat.add_comm b (x*ev x p), Nat.add_assoc, Nat.add_assoc]

theorem scaleEv (x a : Nat) (p : List Nat) :
    ev x (times a p) = a * ev x p := by
  induction p with
  | nil => exact (Nat.mul_zero _).symm
  | cons b q ih =>
    change a*b+x*ev x (times a q) = a*(b+x*ev x q)
    rw [ih,Nat.mul_add,← assoc x, Nat.mul_comm x a, assoc]

theorem mulEv (x : Nat) (p q : List Nat) :
    ev x (conv p q) = ev x p * ev x q := by
  induction p with
  | nil => exact (Nat.zero_mul _).symm
  | cons a p ih =>
    change ev x (plus (times a q) (0 :: conv p q)) = (a+x*ev x p)*ev x q
    rw [addEv,scaleEv,rightDist]
    change a*ev x q+(0+x*ev x (conv p q)) = _
    rw [Nat.zero_add,ih,assoc]

inductive Expr where
  | lit (a : Nat)
  | var
  | add (a b : Expr)
  | mul (a b : Expr)
open Expr

def coeff : Expr → List Nat
  | lit a => [a]
  | var => [0,1]
  | add a b => plus (coeff a) (coeff b)
  | mul a b => conv (coeff a) (coeff b)
def value (x : Nat) : Expr → Nat
  | lit a => a
  | var => x
  | add a b => value x a + value x b
  | mul a b => value x a * value x b

theorem sound (x : Nat) (p : Expr) : ev x (coeff p) = value x p := by
  induction p with
  | lit a => rfl
  | var => exact (Nat.zero_add (x*1)).trans (Nat.mul_one x)
  | add a b ha hb => exact (addEv x _ _).trans ((congrArg (fun t => t + ev x (coeff b)) ha).trans (congrArg (Nat.add _) hb))
  | mul a b ha hb => exact (mulEv x _ _).trans ((congrArg (fun t => t * ev x (coeff b)) ha).trans (congrArg (Nat.mul _) hb))

theorem reflect (x : Nat) (a b : Expr) (h : coeff a = coeff b) :
    value x a = value x b :=
  (sound x a).symm.trans ((congrArg (ev x) h).trans (sound x b))


-- Gap from 8 for the fourth component.

-- Gap from 8 for the fourth component.
theorem fourthGap (x : Nat) :
    (((8*(x+2))*(x+4))+(8*1)) =
    ((8*(x*x))+((48*x)+72)) :=
  reflect x
    (add (mul (mul (lit 8) (add var (lit 2))) (add var (lit 4))) (mul (lit 8) (lit 1)))
    (add (mul (lit 8) (mul var var)) (add (mul (lit 48) var) (lit 72))) rfl

-- Monic zonal moment at degree four.
theorem fourthMoment (x : Nat) :
    ((x*(x+1))+1) =
    ((1*(x+1))+(x*x)) :=
  reflect x
    (add (mul var (add var (lit 1))) (lit 1))
    (add (mul (lit 1) (add var (lit 1))) (mul var var)) rfl

-- Numerator of the secant parameter.
theorem quadraticSecant (x : Nat) :
    (((x+4)+(2*2))+x) =
    ((2*x)+8) :=
  reflect x
    (add (add (add var (lit 4)) (mul (lit 2) (lit 2))) var)
    (add (mul (lit 2) var) (lit 8)) rfl

-- Low dimensional derivative formula, after clearing factors.
theorem secantValue (x : Nat) :
    (((12*x)*(x+4))+(((x*(x+4))*x)+((1*(x+4))*((x+4)+8)))) =
    (((12*1)*(x+4))+(((x*(x+4))*((x+4)+8))+((1*(x+4))*x))) :=
  reflect x
    (add (mul (mul (lit 12) var) (add var (lit 4))) (add (mul (mul var (add var (lit 4))) var) (mul (mul (lit 1) (add var (lit 4))) (add (add var (lit 4)) (lit 8)))))
    (add (mul (mul (lit 12) (lit 1)) (add var (lit 4))) (add (mul (mul var (add var (lit 4))) (add (add var (lit 4)) (lit 8))) (mul (mul (lit 1) (add var (lit 4))) var))) rfl

-- Fourth versus second above the switch, divided by 8.
theorem fourthComparison (x : Nat) :
    ((((x*x)*x)+(((x*2)+(1*x))*(x+2)))+(1*(x+4))) =
    (((1*x)+(((x*x)+(1*2))*(x+2)))+(x*(x+4))) :=
  reflect x
    (add (add (mul (mul var var) var) (mul (add (mul var (lit 2)) (mul (lit 1) var)) (add var (lit 2)))) (mul (lit 1) (add var (lit 4))))
    (add (add (mul (lit 1) var) (mul (add (mul var var) (mul (lit 1) (lit 2))) (add var (lit 2)))) (mul var (add var (lit 4)))) rfl

-- Sixth degree, fourth component from the signed product.
theorem sixthProduct (x : Nat) :
    (((((48*x)*(x+1))*x)+(((48*1)*(x+1))*2))+(((48*x)*1)+((48*2)*(x*x)))) =
    (((((48*x)*(x+1))*2)+(((48*1)*(x+1))*x))+(((48*x)*(x*x))+((48*2)*1))) :=
  reflect x
    (add (add (mul (mul (mul (lit 48) var) (add var (lit 1))) var) (mul (mul (mul (lit 48) (lit 1)) (add var (lit 1))) (lit 2))) (add (mul (mul (lit 48) var) (lit 1)) (mul (mul (lit 48) (lit 2)) (mul var var))))
    (add (add (mul (mul (mul (lit 48) var) (add var (lit 1))) (lit 2)) (mul (mul (mul (lit 48) (lit 1)) (add var (lit 1))) var)) (add (mul (mul (lit 48) var) (mul var var)) (mul (mul (lit 48) (lit 2)) (lit 1)))) rfl

-- Sixth versus top after removing common factors.
theorem sixthTop (x : Nat) :
    (((3*x)*(x+6))+48) =
    ((((3*2)*(x+6))+((2*(x+3))*(x+2)))+((x*x)+(2*x))) :=
  reflect x
    (add (mul (mul (lit 3) var) (add var (lit 6))) (lit 48))
    (add (add (mul (mul (lit 3) (lit 2)) (add var (lit 6))) (mul (mul (lit 2) (add var (lit 3))) (add var (lit 2)))) (add (mul var var) (mul (lit 2) var))) rfl

-- Sixth versus the derivative bound of the second component.
theorem sixthLower (x : Nat) :
    ((((8*x)*x)*(x+1))+((((50*x)*x)+(184*x))+192)) =
    (((((8*x)*2)*(x+1))+(((3*(x+2))*(x+4))*(x+8)))+(((5*x)*x)*x)) :=
  reflect x
    (add (mul (mul (mul (lit 8) var) var) (add var (lit 1))) (add (add (mul (mul (lit 50) var) var) (mul (lit 184) var)) (lit 192)))
    (add (add (mul (mul (mul (lit 8) var) (lit 2)) (add var (lit 1))) (mul (mul (mul (lit 3) (add var (lit 2))) (add var (lit 4))) (add var (lit 8)))) (mul (mul (mul (lit 5) var) var) var)) rfl

-- Positive comparison for dimension 14+x.
theorem sixthTail (x : Nat) :
    (((5*(14+x))*(14+x))*(14+x)) =
    (((((50*(14+x))*(14+x))+(184*(14+x)))+192)+((((((5*x)*x)*x)+((160*x)*x))+(1356*x))+1152)) :=
  reflect x
    (mul (mul (mul (lit 5) (add (lit 14) var)) (add (lit 14) var)) (add (lit 14) var))
    (add (add (add (mul (mul (lit 50) (add (lit 14) var)) (add (lit 14) var)) (mul (lit 184) (add (lit 14) var))) (lit 192)) (add (add (add (mul (mul (mul (lit 5) var) var) var) (mul (mul (lit 160) var) var)) (mul (lit 1356) var)) (lit 1152))) rfl

-- Squared cubic norm gap with factor 3(d+2)^2.
theorem cubicSquare (x : Nat) :
    (((((x+2)*(x+2))*(x+2))+(((27*x)*2)+((27*2)*x)))+((((x*x)+(1*10))*10)+(((x*10)+(1*x))*x))) =
    ((((27*x)*x)+((27*2)*2))+((((x*x)+(1*10))*x)+(((x*10)+(1*x))*10))) :=
  reflect x
    (add (add (mul (mul (add var (lit 2)) (add var (lit 2))) (add var (lit 2))) (add (mul (mul (lit 27) var) (lit 2)) (mul (mul (lit 27) (lit 2)) var))) (add (mul (add (mul var var) (mul (lit 1) (lit 10))) (lit 10)) (mul (add (mul var (lit 10)) (mul (lit 1) var)) var)))
    (add (add (mul (mul (lit 27) var) var) (mul (mul (lit 27) (lit 2)) (lit 2))) (add (mul (add (mul var var) (mul (lit 1) (lit 10))) var) (mul (add (mul var (lit 10)) (mul (lit 1) var)) (lit 10)))) rfl

-- Four times one minus the square at x=(ut)^2.
theorem cubicContact (x : Nat) :
    ((4+(((x*3)*x)+((x*x)*3)))+((((1*1)+(x*x))*x)+(((1*x)+(x*1))*4))) =
    ((((x*3)*3)+((x*x)*x))+((((1*1)+(x*x))*4)+(((1*x)+(x*1))*x))) :=
  reflect x
    (add (add (lit 4) (add (mul (mul var (lit 3)) var) (mul (mul var var) (lit 3)))) (add (mul (add (mul (lit 1) (lit 1)) (mul var var)) var) (mul (add (mul (lit 1) var) (mul var (lit 1))) (lit 4))))
    (add (add (mul (mul var (lit 3)) (lit 3)) (mul (mul var var) var)) (add (mul (add (mul (lit 1) (lit 1)) (mul var var)) (lit 4)) (mul (add (mul (lit 1) var) (mul var (lit 1))) var))) rfl

-- Cleared strict margin of the degree-five test.
theorem oddProbe (x : Nat) :
    (((100*(997*x))+(100003*2))+(303*x)) =
    (((100*1978)+(100003*x))+2206) :=
  reflect x
    (add (add (mul (lit 100) (mul (lit 997) var)) (mul (lit 100003) (lit 2))) (mul (lit 303) var))
    (add (add (mul (lit 100) (lit 1978)) (mul (lit 100003) var)) (lit 2206)) rfl

-- Even endpoint before subtracting (n-1)d.
theorem evenSecond (x : Nat) :
    ((((2*x)*(2*x))+((x*4)+(1*(4*x))))+(6*1)) =
    ((((2*x)*1)+((x*(4*x))+(1*4)))+((6*x)+2)) :=
  reflect x
    (add (add (mul (mul (lit 2) var) (mul (lit 2) var)) (add (mul var (lit 4)) (mul (lit 1) (mul (lit 4) var)))) (mul (lit 6) (lit 1)))
    (add (add (mul (mul (lit 2) var) (lit 1)) (add (mul var (mul (lit 4) var)) (mul (lit 1) (lit 4)))) (add (mul (lit 6) var) (lit 2))) rfl

-- Odd endpoint before subtracting (2n-1)d.
theorem oddSecond (x : Nat) :
    ((((4*x)*((2*x)+1))+(((2*x)*2)+(1*(4*x))))+(6*1)) =
    ((((2*x)*(4*x))+(1*2))+((6*(2*x))+4)) :=
  reflect x
    (add (add (mul (mul (lit 4) var) (add (mul (lit 2) var) (lit 1))) (add (mul (mul (lit 2) var) (lit 2)) (mul (lit 1) (mul (lit 4) var)))) (mul (lit 6) (lit 1)))
    (add (add (mul (mul (lit 2) var) (mul (lit 4) var)) (mul (lit 1) (lit 2))) (add (mul (lit 6) (mul (lit 2) var)) (lit 4))) rfl

-- Sixteen times the slope at s=1, d=11.
theorem thirdSlope (x : Nat) :
    (((((8*x)+8)*((16+((2*x)*x))+x))+(((((8*(2*x))*x)+((8*3)*1))*1)+((((8*(2*x))*1)+((8*3)*x))*x)))+(((8*(2*x))*3)+((8*3)*x))) =
    (((((8*x)+8)*((8*(x+1))+2))+(((((8*(2*x))*x)+((8*3)*1))*x)+((((8*(2*x))*1)+((8*3)*x))*1)))+(((8*(2*x))*x)+((8*3)*3))) :=
  reflect x
    (add (add (mul (add (mul (lit 8) var) (lit 8)) (add (add (lit 16) (mul (mul (lit 2) var) var)) var)) (add (mul (add (mul (mul (lit 8) (mul (lit 2) var)) var) (mul (mul (lit 8) (lit 3)) (lit 1))) (lit 1)) (mul (add (mul (mul (lit 8) (mul (lit 2) var)) (lit 1)) (mul (mul (lit 8) (lit 3)) var)) var))) (add (mul (mul (lit 8) (mul (lit 2) var)) (lit 3)) (mul (mul (lit 8) (lit 3)) var)))
    (add (add (mul (add (mul (lit 8) var) (lit 8)) (add (mul (lit 8) (add var (lit 1))) (lit 2))) (add (mul (add (mul (mul (lit 8) (mul (lit 2) var)) var) (mul (mul (lit 8) (lit 3)) (lit 1))) var) (mul (add (mul (mul (lit 8) (mul (lit 2) var)) (lit 1)) (mul (mul (lit 8) (lit 3)) var)) (lit 1)))) (add (mul (mul (lit 8) (mul (lit 2) var)) var) (mul (mul (lit 8) (lit 3)) (lit 3)))) rfl

-- Twice the negative derivative of the slope at s=1, n=4+x.
theorem slopeDecrease (x : Nat) :
    (((8*((x+4)+1))*(x+4))+(((2*(2*(x+4)))*1)+((2*3)*(x+4)))) =
    ((((8*((x+4)+1))*3)+(((2*(2*(x+4)))*(x+4))+((2*3)*1)))+((((4*x)*x)+(26*x))+10)) :=
  reflect x
    (add (mul (mul (lit 8) (add (add var (lit 4)) (lit 1))) (add var (lit 4))) (add (mul (mul (lit 2) (mul (lit 2) (add var (lit 4)))) (lit 1)) (mul (mul (lit 2) (lit 3)) (add var (lit 4)))))
    (add (add (mul (mul (lit 8) (add (add var (lit 4)) (lit 1))) (lit 3)) (add (mul (mul (lit 2) (mul (lit 2) (add var (lit 4)))) (add var (lit 4))) (mul (mul (lit 2) (lit 3)) (lit 1)))) (add (add (mul (mul (lit 4) var) var) (mul (lit 26) var)) (lit 10))) rfl

-- Full discriminant numerator at d=11, n=11+x.
theorem thirdTail (x : Nat) :
    ((((((((((8*(11+x))*(11+x))*(2*(11+x)))+(((8*(11+x))*1)*3))*(2*(11+x)))+(((((8*(11+x))*(11+x))*3)+(((8*(11+x))*1)*(2*(11+x))))*1))*((4*x)+47))+((((((8*(11+x))*((11+x)+1))*3)+(((8*1)*((11+x)+1))*(2*(11+x))))*((4*x)+47))*((4*x)+49)))+((((((2*(11+x))*(11+x))+(11+x))*((4*x)+47))*((4*x)+47))*((4*x)+49)))+(((((4*x)+49)*3)*(17*(11+x)))+((((4*x)+49)*(17*(11+x)))*3))) =
    (((((((((((8*(11+x))*(11+x))*(2*(11+x)))+(((8*(11+x))*1)*3))*1)+(((((8*(11+x))*(11+x))*3)+(((8*(11+x))*1)*(2*(11+x))))*(2*(11+x))))*((4*x)+47))+((((((8*(11+x))*((11+x)+1))*(2*(11+x)))+(((8*1)*((11+x)+1))*3))*((4*x)+47))*((4*x)+49)))+(((2*((4*x)+47))*((4*x)+47))*((4*x)+49)))+(((((4*x)+49)*3)*3)+((((4*x)+49)*(17*(11+x)))*(17*(11+x)))))+((((((52*x)*x)*x)+((1229*x)*x))+(7769*x))+5467)) :=
  reflect x
    (add (add (add (mul (add (mul (add (mul (mul (mul (lit 8) (add (lit 11) var)) (add (lit 11) var)) (mul (lit 2) (add (lit 11) var))) (mul (mul (mul (lit 8) (add (lit 11) var)) (lit 1)) (lit 3))) (mul (lit 2) (add (lit 11) var))) (mul (add (mul (mul (mul (lit 8) (add (lit 11) var)) (add (lit 11) var)) (lit 3)) (mul (mul (mul (lit 8) (add (lit 11) var)) (lit 1)) (mul (lit 2) (add (lit 11) var)))) (lit 1))) (add (mul (lit 4) var) (lit 47))) (mul (mul (add (mul (mul (mul (lit 8) (add (lit 11) var)) (add (add (lit 11) var) (lit 1))) (lit 3)) (mul (mul (mul (lit 8) (lit 1)) (add (add (lit 11) var) (lit 1))) (mul (lit 2) (add (lit 11) var)))) (add (mul (lit 4) var) (lit 47))) (add (mul (lit 4) var) (lit 49)))) (mul (mul (mul (add (mul (mul (lit 2) (add (lit 11) var)) (add (lit 11) var)) (add (lit 11) var)) (add (mul (lit 4) var) (lit 47))) (add (mul (lit 4) var) (lit 47))) (add (mul (lit 4) var) (lit 49)))) (add (mul (mul (add (mul (lit 4) var) (lit 49)) (lit 3)) (mul (lit 17) (add (lit 11) var))) (mul (mul (add (mul (lit 4) var) (lit 49)) (mul (lit 17) (add (lit 11) var))) (lit 3))))
    (add (add (add (add (mul (add (mul (add (mul (mul (mul (lit 8) (add (lit 11) var)) (add (lit 11) var)) (mul (lit 2) (add (lit 11) var))) (mul (mul (mul (lit 8) (add (lit 11) var)) (lit 1)) (lit 3))) (lit 1)) (mul (add (mul (mul (mul (lit 8) (add (lit 11) var)) (add (lit 11) var)) (lit 3)) (mul (mul (mul (lit 8) (add (lit 11) var)) (lit 1)) (mul (lit 2) (add (lit 11) var)))) (mul (lit 2) (add (lit 11) var)))) (add (mul (lit 4) var) (lit 47))) (mul (mul (add (mul (mul (mul (lit 8) (add (lit 11) var)) (add (add (lit 11) var) (lit 1))) (mul (lit 2) (add (lit 11) var))) (mul (mul (mul (lit 8) (lit 1)) (add (add (lit 11) var) (lit 1))) (lit 3))) (add (mul (lit 4) var) (lit 47))) (add (mul (lit 4) var) (lit 49)))) (mul (mul (mul (lit 2) (add (mul (lit 4) var) (lit 47))) (add (mul (lit 4) var) (lit 47))) (add (mul (lit 4) var) (lit 49)))) (add (mul (mul (add (mul (lit 4) var) (lit 49)) (lit 3)) (lit 3)) (mul (mul (add (mul (lit 4) var) (lit 49)) (mul (lit 17) (add (lit 11) var))) (mul (lit 17) (add (lit 11) var))))) (add (add (add (mul (mul (mul (lit 52) var) var) var) (mul (mul (lit 1229) var) var)) (mul (lit 7769) var)) (lit 5467))) rfl


theorem dctStep (s m t : Nat) (hs : 3*s ≤ 2*m) (ht : 4*m ≤ t) :
    3*(s+2*m) ≤ 2*t := by
  rw [Nat.mul_add]
  have h : 2*m+3*(2*m) = 2*(4*m) := by
    rw [← assoc, ← assoc, ← rightDist]
  exact Nat.le_trans (Nat.add_le_add_right hs _) (h.symm ▸ Nat.mul_le_mul_left 2 ht)

theorem dctBlend (a b m v w : Nat) (hv : v < m) (hw : w < m)
    (h : 0 < a+b) : a*v+b*w < (a+b)*m := by
  rw [rightDist]
  cases a with
  | zero =>
    rw [Nat.zero_add] at h
    rw [Nat.zero_mul,Nat.zero_mul,Nat.zero_add,Nat.zero_add]
    exact Nat.mul_lt_mul_of_pos_left hw h
  | succ a =>
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hv (Nat.succ_pos a)) _)
      (Nat.add_le_add_left (Nat.mul_le_mul_left b (Nat.le_of_lt hw)) _)

theorem tailPositive (x : Nat) :
    0 < 52*x*x*x+1229*x*x+7769*x+5467 := Nat.succ_pos _

theorem slopePersistence (g l c x y : Nat) (h : x ≤ y) :
    g*x*x+l*x+c ≤ g*y*y+l*y+c :=
  Nat.add_le_add_right (Nat.add_le_add
    (Nat.mul_le_mul (Nat.mul_le_mul_left g h) h) (Nat.mul_le_mul_left l h)) _

-- q=m-2. The two implications bracket the first admissible dimension.
theorem secondSmall :
    (1*9 < 1*6+4 ∧ 1*6+4 ≤ 1*10) ∧ (2*7 < 2*6+4 ∧ 2*6+4 ≤ 2*8) ∧
    (3*7 < 3*6+4 ∧ 3*6+4 ≤ 3*8) := by decide

theorem secondThreshold (q d : Nat) (hq : 4 ≤ q) :
    (d ≤ 6 → q*d < q*6+4) ∧ (7 ≤ d → q*6+4 ≤ q*d) :=
  ⟨fun h => Nat.lt_of_le_of_lt (Nat.mul_le_mul_left q h) (Nat.lt_add_of_pos_right (by decide)),
   fun h => Nat.le_trans (Nat.add_le_add_left hq (q*6)) (Nat.mul_le_mul_left q h)⟩

-- The two parts of 16*a*b*y^2*Phi(x/y) before taking their difference.
def thirdNode (n d x y : Nat) : Nat × Nat :=
  let a := d+4*n-8
  let b := a+2
  (16*a*b*x*x+(2*n*n+n-2)*a*b*y*y+8*n*(n-1)*(2*n-3)*(2*n-1)*y*y,
   8*((d+6)*n+d-14)*b*x*y+8*(n*n-1)*(2*n-3)*b*y*y)

def passes (n d x y : Nat) : Bool :=
  Nat.ble (thirdNode n d x y).2 (thirdNode n d x y).1

theorem exceptionalNodes :
    passes 3 19 0 1 = true ∧ passes 3 19 1 4 = true ∧
    passes 3 19 3 4 = true ∧ passes 3 19 1 1 = true ∧
    passes 3 18 3 4 = false ∧ passes 5 12 1 1 = false ∧
    passes 7 11 1 1 = false ∧ passes 8 11 1 1 = false ∧
    passes 9 11 1 1 = false := by decide

def nodeZero (n d x y : Nat) : Bool :=
  (thirdNode n d x y).1 == (thirdNode n d x y).2

theorem predecessorRoots :
    nodeZero 4 14 1 1 = true ∧ nodeZero 4 14 9 11 = true ∧
    nodeZero 6 12 1 1 = true ∧ nodeZero 6 12 25 28 = true ∧
    nodeZero 10 11 1 1 = true ∧ nodeZero 10 11 81 86 = true := by decide

-- Nonnegative numerators and positive denominators in Sections 4 and 5.
def topFour (d : Nat) := (8*(d*d-1),(d+2)*(d+4))
def lowerFour (d : Nat) :=
  if d ≤ 7 then ((d-1)*(d+4),3*d) else (8*(d-1)*(d-2),d*(d+4))
def fourthOfSix (d : Nat) := (48*(d-2)*(d*d-1),(d+2)*(d+4)*(d+8))
def cubicSquared (d : Nat) :=
  if d ≤ 10 then (d+2,3) else (9*(d-2)*(d-2),(d+2)*(d+2))

def fractionIs (v : Nat × Nat) (p q : Nat) : Bool :=
  (0 < v.2 : Bool) && (0 < q : Bool) && (v.1*q == p*v.2)

theorem lowNormChecks :
    fractionIs (topFour 4) 5 2 = true ∧ fractionIs (topFour 51) 4160 583 = true ∧
    fractionIs (lowerFour 7) 22 7 = true ∧ fractionIs (lowerFour 8) 7 2 = true ∧
    fractionIs (lowerFour 52) 1275 182 = true ∧
    fractionIs (cubicSquared 2) 4 3 = true ∧ fractionIs (cubicSquared 10) 4 1 = true ∧
    fractionIs (cubicSquared 11) 729 169 = true ∧
    (fourthOfSix 37).1 ≤ 32*(fourthOfSix 37).2 ∧
    32*(fourthOfSix 38).2 < (fourthOfSix 38).1 := by decide

def beatsSecond (d p q : Nat) : Bool :=
  Nat.ble (p*(fourthOfSix d).2) (q*(fourthOfSix d).1)

theorem smallSextics :
    beatsSecond 7 320 77 = true ∧ beatsSecond 8 14 3 = true ∧
    beatsSecond 9 1792 351 = true ∧ beatsSecond 10 192 35 = true ∧
    beatsSecond 11 64 11 = true ∧ beatsSecond 12 55 9 = true ∧
    beatsSecond 13 1408 221 = true := by decide


theorem lowFourth :
    (3*2*8*(2*2-1) ≥ (2-1)*(2+4)*(2+2)*(2+4)) ∧
    (3*3*8*(3*3-1) ≥ (3-1)*(3+4)*(3+2)*(3+4)) ∧
    (3*4*8*(4*4-1) ≥ (4-1)*(4+4)*(4+2)*(4+4)) ∧
    (3*5*8*(5*5-1) ≥ (5-1)*(5+4)*(5+2)*(5+4)) ∧
    (3*6*8*(6*6-1) ≥ (6-1)*(6+4)*(6+2)*(6+4)) ∧
    (3*7*8*(7*7-1) ≥ (7-1)*(7+4)*(7+2)*(7+4)) := by decide

def disc (n d : Nat) : Nat × Nat :=
  let a := d+4*n-8
  let b := a+2
  let c := (d+6)*n+d-14
  (8*n*(n-1)*(2*n-3)*(2*n-1)*a+(2*n*n+n-2)*a*a*b,
   8*(n-1)*(n+1)*(2*n-3)*a*b+b*c*c)

theorem finiteDisc :
    (disc 3 19).1+2565 = (disc 3 19).2 ∧
    (disc 4 15).1 = (disc 4 15).2+1305 ∧
    (disc 5 13).1 = (disc 5 13).2+603 ∧
    (disc 6 13).1 = (disc 6 13).2+9117 ∧
    (disc 7 12).1 = (disc 7 12).2+5088 ∧
    (disc 8 12).1 = (disc 8 12).2+14824 ∧
    (disc 9 12).1 = (disc 9 12).2+28800 ∧
    (disc 10 12).1 = (disc 10 12).2+47688 := by decide

theorem fourTerms :
    8*10*9*17*19*44 = 10232640 ∧ 8*9*11*17*44*46 = 27251136 ∧
    208*44*44*46 = 18523648 ∧ 46*178*178 = 1457464 ∧
    10232640+18523648 = 47688+27251136+1457464 := by decide

theorem radicalSigns :
    14*14 < 2*11*11 ∧ 11*11 < 3*7*7 ∧ 2307*2307 < 5*1849*1849 := by decide
#print axioms rightDist
#print axioms assoc
#print axioms ev
#print axioms plus
#print axioms times
#print axioms conv
#print axioms addEv
#print axioms scaleEv
#print axioms mulEv
#print axioms coeff
#print axioms value
#print axioms sound
#print axioms reflect
#print axioms fourthGap
#print axioms fourthMoment
#print axioms quadraticSecant
#print axioms secantValue
#print axioms fourthComparison
#print axioms sixthProduct
#print axioms sixthTop
#print axioms sixthLower
#print axioms sixthTail
#print axioms cubicSquare
#print axioms cubicContact
#print axioms oddProbe
#print axioms evenSecond
#print axioms oddSecond
#print axioms thirdSlope
#print axioms slopeDecrease
#print axioms thirdTail
#print axioms dctStep
#print axioms dctBlend
#print axioms tailPositive
#print axioms slopePersistence
#print axioms Expr
#print axioms secondSmall
#print axioms secondThreshold
#print axioms thirdNode
#print axioms passes
#print axioms exceptionalNodes
#print axioms nodeZero
#print axioms predecessorRoots
#print axioms topFour
#print axioms lowerFour
#print axioms fourthOfSix
#print axioms cubicSquared
#print axioms fractionIs
#print axioms lowNormChecks
#print axioms beatsSecond
#print axioms smallSextics
#print axioms lowFourth
#print axioms disc
#print axioms finiteDisc
#print axioms fourTerms
#print axioms radicalSigns
end HarmonicBounds
