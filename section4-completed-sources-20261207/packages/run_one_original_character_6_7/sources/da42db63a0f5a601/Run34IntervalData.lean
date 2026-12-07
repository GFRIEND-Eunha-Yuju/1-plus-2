import Section4Integration.Run34RectangleArithmetic

/-! Executable directed interval data, separated from real-valued proof fields.
Every projection theorem is exact; multiplication retains all four corners. -/
namespace Section4Integration.Run34IntervalData
open ChenSections.LowerRowProof
open scoped BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 65536

structure Data where
  lo : ℚ
  hi : ℚ
  valid : Bool
  deriving DecidableEq

def data {x : ℝ} (a : Bound x) : Data := ⟨a.lo,a.hi,a.valid⟩
def exactQ (q : ℚ) : Data := ⟨q,q,true⟩
def boxQ (lo hi : ℚ) : Data := ⟨lo,hi,true⟩
def add (a b : Data) : Data := ⟨a.lo+b.lo,a.hi+b.hi,a.valid && b.valid⟩
def neg (a : Data) : Data := ⟨-a.hi,-a.lo,a.valid⟩
def sub (a b : Data) : Data := add a (neg b)
def mul (a b : Data) : Data :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
   max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi)),a.valid && b.valid⟩
def inv (a : Data) : Data := ⟨1/a.hi,1/a.lo,a.valid && decide (0<a.lo)⟩
def div (a b : Data) : Data := mul a (inv b)
def round (a : Data) : Data :=
  ⟨⌊a.lo*(10^22:ℚ)⌋/(10^22:ℚ),⌈a.hi*(10^22:ℚ)⌉/(10^22:ℚ),a.valid⟩
def minimum (a b : Data) : Data := ⟨min a.lo b.lo,min a.hi b.hi,a.valid && b.valid⟩
def square (a : Data) : Data := mul a a

def logarithm (q : ℚ) : Data :=
  let k := Nat.log2 ⌊q⌋₊
  let v : ℚ := q/(2^k)
  let x : ℚ := (v-1)/(v+1)
  let p := 2* ∑ i ∈ Finset.range 18, x^(2*i+1)/(2*i+1)
  let r := 2*x^37/(1-x^2)
  round ⟨k*(0.6931471803:ℚ)+p,k*(0.6931471808:ℚ)+p+r,
    decide (0≤x ∧ x<1 ∧ (1+x)/(1-x)=v ∧ 0<v ∧ q=2^k*v)⟩

def logPos (a : Data) : Data :=
  ⟨(logarithm a.lo).lo,(logarithm a.hi).hi,
   a.valid && decide (0<a.lo) && (logarithm a.lo).valid && (logarithm a.hi).valid⟩

def mass (a u : Data) : Data :=
  logPos (div (add u (exactQ (1/100))) (sub a (exactQ (1/100))))
def endpoint (a u : Data) (t : ℚ) : Data :=
  let eta := exactQ (1/100)
  let two := exactQ 2
  let radius := exactQ t
  let left := minimum (inv a) (div (div two (mul eta (sub a eta))) radius)
  let right := minimum (inv u) (div (div (mul two (add u eta)) (mul eta (square u))) radius)
  let middle := minimum (sub (inv a) (inv u)) (div (div two (square a)) radius)
  div (add (add left right) middle) radius

def quadratic (a u : Data) : Data :=
  let eta := exactQ (1/100)
  let two := exactQ 2
  add (add (div two (mul eta (sub a eta))) (div two (mul eta u))) (div two (square a))

def cap (a u : Data) (t : ℚ) : Data :=
  if t≤0 then mass a u else
    let radius := exactQ t
    let linear := div (div (exactQ 2) a) radius
    let quad := div (quadratic a u) (square radius)
    minimum (endpoint a u t) (minimum (mass a u) (minimum linear quad))

@[simp] theorem data_transport {x y : ℝ} (a : Bound x) (h : x=y) :
    data (a.transport h) = data a := rfl
@[simp] theorem data_exact (q : ℚ) : data (Bound.exact q) = exactQ q := rfl
@[simp] theorem data_box (x : ℝ) (lo hi : ℚ) (h : (lo:ℝ)≤x ∧ x≤(hi:ℝ)) :
    data (Run2RectangleCap.box x lo hi h) = boxQ lo hi := rfl
@[simp] theorem data_add {x y : ℝ} (a : Bound x) (b : Bound y) :
    data (a.add b) = add (data a) (data b) := rfl
@[simp] theorem data_sub {x y : ℝ} (a : Bound x) (b : Bound y) :
    data (a.sub b) = sub (data a) (data b) := rfl
@[simp] theorem data_mul {x y : ℝ} (a : Bound x) (b : Bound y) :
    data (a.mul b) = mul (data a) (data b) := rfl
@[simp] theorem data_inv {x : ℝ} (a : Bound x) : data a.invPos = inv (data a) := rfl
@[simp] theorem data_div {x y : ℝ} (a : Bound x) (b : Bound y) :
    data (a.divPos b) = div (data a) (data b) := rfl
@[simp] theorem data_round {x : ℝ} (a : Bound x) : data a.round = round (data a) := rfl
@[simp] theorem data_min {x y : ℝ} (a : Bound x) (b : Bound y) :
    data (Run2RectangleCap.minimum a b) = minimum (data a) (data b) := rfl
@[simp] theorem data_square {x : ℝ} (a : Bound x) :
    data (Run2RectangleCap.square a) = square (data a) := rfl
@[simp] theorem data_logarithm (q : ℚ) : data (Bound.logarithm q) = logarithm q := rfl
@[simp] theorem data_logPos {x : ℝ} (a : Bound x) :
    data (Run2RectangleCap.logPos a) = logPos (data a) := rfl
@[simp] theorem data_mass {x y : ℝ} (a : Bound x) (u : Bound y) :
    data (Run2RectangleCap.mass a u) = mass (data a) (data u) := by
  simp only [Run2RectangleCap.mass,data_transport,data_logPos,data_div,data_add,data_sub,data_exact,mass]
@[simp] theorem data_endpoint {x y : ℝ} (a : Bound x) (u : Bound y) (t : ℚ) :
    data (Run2RectangleCap.endpoint a u t) = endpoint (data a) (data u) t := by
  simp only [Run2RectangleCap.endpoint,data_transport,data_div,data_add,data_min,data_inv,
    data_mul,data_sub,data_exact,data_square,endpoint]
@[simp] theorem data_quadratic {x y : ℝ} (a : Bound x) (u : Bound y) :
    data (Run2RectangleCap.quadratic a u) = quadratic (data a) (data u) := by
  simp only [Run2RectangleCap.quadratic,data_transport,data_add,data_div,data_mul,data_sub,
    data_square,data_exact,quadratic]
@[simp] theorem data_cap {x y : ℝ} (a : Bound x) (u : Bound y) (t : ℚ) :
    data (Run2RectangleCap.cap a u t) = cap (data a) (data u) t := by
  by_cases ht : t≤0
  · simp only [Run2RectangleCap.cap,ht,dite_true,data_transport,data_mass,cap,ite_true]
  · simp only [Run2RectangleCap.cap,ht,dite_false,data_transport,data_min,data_endpoint,
      data_mass,data_div,data_quadratic,data_square,data_exact,cap,ite_false]

end Section4Integration.Run34IntervalData
