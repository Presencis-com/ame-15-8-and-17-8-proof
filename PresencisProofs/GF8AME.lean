module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.ZMod.Basic

/-!
# General GF(8) Circulant Graph-State AME Verification Engine

Proves that any symmetric zero-diagonal `C_n`-circulant adjacency matrix `W` over
`GF(8) = F_2[x]/(x^3 + x + 1)` with `Nat.Coprime (n / 2) n` defines an
`OpenQuantumProblem35.IsAME` pure state on `n` parties of local dimension `8`,
provided a list of `Nat.choose n (n / 2) / n` strictly-increasing, cyclically-minimal
canonical cut representatives each carries an explicit left-inverse matrix `L`
satisfying `L * W_{T, A} = I_{n/2}` over `GF(8)`.

Zero `sorry`, zero `native_decide`, strictly standard Lean 4 axioms.
-/

@[expose] public section

open scoped BigOperators

namespace OpenQuantumProblem35

abbrev Config (n d : ℕ) := Fin n → Fin d

abbrev StateVector (n d : ℕ) := EuclideanSpace ℂ (Config n d)

abbrev mkStateVector {n d : ℕ} (ψ : Config n d → ℂ) : StateVector n d :=
  WithLp.toLp 2 ψ

instance {n d : ℕ} : CoeFun (StateVector n d) (fun _ => Config n d → ℂ) where
  coe ψ := ψ.ofLp

def IsNormalized {n d : ℕ} (ψ : StateVector n d) : Prop :=
  ‖ψ‖ = 1

def permuteConfig {n d : ℕ} (π : Equiv.Perm (Fin n)) (x : Config n d) : Config n d :=
  fun i => x (π i)

def permuteState {n d : ℕ} (π : Equiv.Perm (Fin n)) (ψ : StateVector n d) : StateVector n d :=
  mkStateVector fun x => ψ (permuteConfig π x)

def combineFirst {n d : ℕ} (m : ℕ) (hm : m ≤ n)
    (x : Config m d) (y : Config (n - m) d) : Config n d :=
  fun i =>
    if hi : i.1 < m then
      x ⟨i.1, hi⟩
    else
      y ⟨i.1 - m, by
        have him : m ≤ i.1 := Nat.le_of_not_gt hi
        omega⟩

def leftIndex {m n : ℕ} (hm : m ≤ n) (i : Fin m) : Fin n :=
  ⟨i.1, lt_of_lt_of_le i.2 hm⟩

def rightIndex {m n : ℕ} (hm : m ≤ n) (i : Fin (n - m)) : Fin n :=
  ⟨m + i.1, by omega⟩

noncomputable def reducedDensityFirst {n d : ℕ} (m : ℕ) (hm : m ≤ n) (ψ : StateVector n d) :
    Matrix (Config m d) (Config m d) ℂ :=
  fun x y =>
    ∑ z : Config (n - m) d,
      ψ (combineFirst (n := n) (d := d) m hm x z) *
        star (ψ (combineFirst (n := n) (d := d) m hm y z))

noncomputable def maximallyMixed (m d : ℕ) :
    Matrix (Config m d) (Config m d) ℂ :=
  ((Fintype.card (Config m d) : ℂ)⁻¹) •
    (1 : Matrix (Config m d) (Config m d) ℂ)

def HasMaximallyMixedFirstReduction {n d : ℕ} (m : ℕ) (hm : m ≤ n)
    (ψ : StateVector n d) : Prop :=
  reducedDensityFirst (n := n) (d := d) m hm ψ = maximallyMixed m d

def IsAME {n d : ℕ} (ψ : StateVector n d) : Prop :=
  IsNormalized ψ ∧
    ∀ π : Equiv.Perm (Fin n),
      HasMaximallyMixedFirstReduction (n := n) (d := d)
        (n / 2) (Nat.div_le_self n 2) (permuteState π ψ)

def ExistsAME (n d : ℕ) : Prop :=
  ∃ ψ : StateVector n d, IsAME (n := n) (d := d) ψ

end OpenQuantumProblem35

namespace PresencisGF8AME

open OpenQuantumProblem35

/-! ## Section 1: Fast Constructor-Based `GF(8) = F_2[x]/(x^3 + x + 1)` -/

inductive F8 : Type
  | f0 | f1 | f2 | f3 | f4 | f5 | f6 | f7
  deriving DecidableEq, Repr

namespace F8

def toFin : F8 → Fin 8
  | f0 => 0 | f1 => 1 | f2 => 2 | f3 => 3
  | f4 => 4 | f5 => 5 | f6 => 6 | f7 => 7

def ofFin : Fin 8 → F8
  | ⟨0, _⟩ => f0 | ⟨1, _⟩ => f1 | ⟨2, _⟩ => f2 | ⟨3, _⟩ => f3
  | ⟨4, _⟩ => f4 | ⟨5, _⟩ => f5 | ⟨6, _⟩ => f6 | ⟨7, _⟩ => f7

def equivFin : F8 ≃ Fin 8 where
  toFun := toFin
  invFun := ofFin
  left_inv x := by cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

instance : Fintype F8 := Fintype.ofEquiv (Fin 8) equivFin.symm

def add : F8 → F8 → F8
  | f0, y => y
  | x, f0 => x
  | f1, f1 => f0 | f1, f2 => f3 | f1, f3 => f2 | f1, f4 => f5 | f1, f5 => f4 | f1, f6 => f7 | f1, f7 => f6
  | f2, f1 => f3 | f2, f2 => f0 | f2, f3 => f1 | f2, f4 => f6 | f2, f5 => f7 | f2, f6 => f4 | f2, f7 => f5
  | f3, f1 => f2 | f3, f2 => f1 | f3, f3 => f0 | f3, f4 => f7 | f3, f5 => f6 | f3, f6 => f5 | f3, f7 => f4
  | f4, f1 => f5 | f4, f2 => f6 | f4, f3 => f7 | f4, f4 => f0 | f4, f5 => f1 | f4, f6 => f2 | f4, f7 => f3
  | f5, f1 => f4 | f5, f2 => f7 | f5, f3 => f6 | f5, f4 => f1 | f5, f5 => f0 | f5, f6 => f3 | f5, f7 => f2
  | f6, f1 => f7 | f6, f2 => f4 | f6, f3 => f5 | f6, f4 => f2 | f6, f5 => f3 | f6, f6 => f0 | f6, f7 => f1
  | f7, f1 => f6 | f7, f2 => f5 | f7, f3 => f4 | f7, f4 => f3 | f7, f5 => f2 | f7, f6 => f1 | f7, f7 => f0

/-- Multiplication in `F_2[x]/(x^3 + x + 1)` with bit representation `a_0 + a_1 x + a_2 x^2`. -/
def mul : F8 → F8 → F8
  | f0, _ => f0
  | _, f0 => f0
  | f1, y => y
  | x, f1 => x
  | f2, f2 => f4 | f2, f3 => f6 | f2, f4 => f3 | f2, f5 => f1 | f2, f6 => f7 | f2, f7 => f5
  | f3, f2 => f6 | f3, f3 => f5 | f3, f4 => f7 | f3, f5 => f4 | f3, f6 => f1 | f3, f7 => f2
  | f4, f2 => f3 | f4, f3 => f7 | f4, f4 => f6 | f4, f5 => f2 | f4, f6 => f5 | f4, f7 => f1
  | f5, f2 => f1 | f5, f3 => f4 | f5, f4 => f2 | f5, f5 => f7 | f5, f6 => f3 | f5, f7 => f6
  | f6, f2 => f7 | f6, f3 => f1 | f6, f4 => f5 | f6, f5 => f3 | f6, f6 => f2 | f6, f7 => f4
  | f7, f2 => f5 | f7, f3 => f2 | f7, f4 => f1 | f7, f5 => f6 | f7, f6 => f4 | f7, f7 => f3

instance : Zero F8 := ⟨f0⟩
instance : One F8 := ⟨f1⟩
instance : Add F8 := ⟨add⟩
instance : Neg F8 := ⟨id⟩
instance : Sub F8 := ⟨add⟩
instance : Mul F8 := ⟨mul⟩

lemma add_assoc' : ∀ a b c : F8, add (add a b) c = add a (add b c) := by decide
lemma zero_add' : ∀ a : F8, add f0 a = a := by decide
lemma add_zero' : ∀ a : F8, add a f0 = a := by decide
lemma add_comm' : ∀ a b : F8, add a b = add b a := by decide
lemma neg_add_cancel' : ∀ a : F8, add a a = f0 := by decide
lemma mul_assoc' : ∀ a b c : F8, mul (mul a b) c = mul a (mul b c) := by decide
lemma one_mul' : ∀ a : F8, mul f1 a = a := by decide
lemma mul_one' : ∀ a : F8, mul a f1 = a := by decide
lemma mul_comm' : ∀ a b : F8, mul a b = mul b a := by decide
lemma zero_mul' : ∀ a : F8, mul f0 a = f0 := by decide
lemma mul_zero' : ∀ a : F8, mul a f0 = f0 := by decide
lemma left_distrib' : ∀ a b c : F8, mul a (add b c) = add (mul a b) (mul a c) := by decide
lemma right_distrib' : ∀ a b c : F8, mul (add a b) c = add (mul a c) (mul b c) := by decide

instance : CommRing F8 where
  add := add
  add_assoc := add_assoc'
  zero := f0
  zero_add := zero_add'
  add_zero := add_zero'
  nsmul := nsmulRec
  add_comm := add_comm'
  neg := id
  sub := add
  zsmul := zsmulRec
  neg_add_cancel := neg_add_cancel'
  mul := mul
  mul_assoc := mul_assoc'
  one := f1
  one_mul := one_mul'
  mul_one := mul_one'
  mul_comm := mul_comm'
  zero_mul := zero_mul'
  mul_zero := mul_zero'
  left_distrib := left_distrib'
  right_distrib := right_distrib'

lemma add_self_eq_zero (a : F8) : a + a = 0 := neg_add_cancel' a

lemma eq_of_add_eq_zero {a b : F8} (h : a + b = 0) : a = b := by
  have h1 : a + b + b = 0 + b := congrArg (· + b) h
  simpa [add_assoc, add_self_eq_zero] using h1

/-- Field trace character `(-1)^{Tr_{GF(8)/GF(2)}(a)}`: `Tr(a) = a_0` on `F_2[x]/(x^3+x+1)`. -/
def signInt : F8 → ℤ
  | f0 => 1 | f1 => -1 | f2 => 1 | f3 => -1
  | f4 => 1 | f5 => -1 | f6 => 1 | f7 => -1

def sign (a : F8) : ℂ := (signInt a : ℂ)

private lemma signInt_add : ∀ a b : F8, signInt (a + b) = signInt a * signInt b := by decide
private lemma signInt_sq : ∀ a : F8, signInt a * signInt a = 1 := by decide
private lemma signInt_ortho : ∀ a : F8,
    (∑ z : F8, signInt (a * z)) = if a = 0 then 8 else 0 := by decide

lemma sign_zero : sign 0 = 1 := by simp [sign, signInt]

lemma sign_add (a b : F8) : sign (a + b) = sign a * sign b := by
  simp only [sign]
  exact_mod_cast signInt_add a b

lemma sign_star (a : F8) : star (sign a) = sign a := by
  simp [sign]

lemma norm_sign (a : F8) : ‖sign a‖ = 1 := by
  cases a <;> simp [sign, signInt]

lemma sign_sum {α : Type*} (s : Finset α) (f : α → F8) :
    sign (∑ i ∈ s, f i) = ∏ i ∈ s, sign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sign_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, sign_add, ih]

lemma sum_sign_mul (a : F8) :
    (∑ z : Fin 8, sign (a * ofFin z)) = if a = 0 then (8 : ℂ) else 0 := by
  have h1 : (∑ z : Fin 8, sign (a * ofFin z)) = ∑ z : F8, sign (a * z) := by
    exact Fintype.sum_equiv equivFin.symm (fun z => sign (a * ofFin z)) (fun z => sign (a * z))
      (fun _ => rfl)
  rw [h1]
  have h2 : (∑ z : F8, sign (a * z)) = ((∑ z : F8, signInt (a * z) : ℤ) : ℂ) := by
    simp [sign]
  rw [h2, signInt_ortho a]
  split_ifs <;> norm_num

lemma prod_sum_sign_mul {r : ℕ} (v : Fin r → F8) :
    (∑ z : Config r 8, sign (∑ j : Fin r, v j * ofFin (z j))) =
      if ∀ j : Fin r, v j = 0 then (8 : ℂ) ^ r else 0 := by
  have hrew :
      (∑ z : Config r 8, sign (∑ j : Fin r, v j * ofFin (z j))) =
        ∑ z : Config r 8, ∏ j : Fin r, sign (v j * ofFin (z j)) := by
    congr 1; ext z; exact sign_sum Finset.univ (fun j => v j * ofFin (z j))
  rw [hrew, ← Fintype.prod_sum (fun j (x : Fin 8) => sign (v j * ofFin x))]
  have hterm : (∏ j : Fin r, ∑ x : Fin 8, sign (v j * ofFin x)) =
      ∏ j : Fin r, (if v j = 0 then (8 : ℂ) else 0) := by
    congr 1; ext j; exact sum_sign_mul (v j)
  rw [hterm]
  by_cases hv : ∀ j : Fin r, v j = 0
  · simp [hv]
  · simp only [hv, ↓reduceIte]
    push Not at hv
    rcases hv with ⟨j0, hj0⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j0) (by simp [hj0])

end F8

/-! ## Section 2: Symmetric Zero-Diagonal Graph States Over `GF(8)` -/

def quadForm {n : ℕ} (W : Fin n → Fin n → F8) (w : Config n 8) : F8 :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j then W i j * F8.ofFin (w i) * F8.ofFin (w j) else 0

noncomputable def gf8GraphState {n : ℕ} (W : Fin n → Fin n → F8) : StateVector n 8 :=
  mkStateVector fun w =>
    (Real.sqrt (((8 : ℝ) ^ n)⁻¹) : ℂ) * F8.sign (quadForm W w)

lemma gf8GraphState_isNormalized {n : ℕ} (W : Fin n → Fin n → F8) :
    IsNormalized (gf8GraphState W) := by
  rw [IsNormalized]
  have hsq : ‖gf8GraphState W‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ w : Config n 8, ‖(gf8GraphState W) w‖ ^ 2 = ((8 : ℝ) ^ n)⁻¹ := by
      intro w
      change ‖(Real.sqrt (((8 : ℝ) ^ n)⁻¹) : ℂ) * F8.sign (quadForm W w)‖ ^ 2 = ((8 : ℝ) ^ n)⁻¹
      rw [norm_mul, F8.norm_sign, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul]
    have hpos : ((8 : ℝ) ^ n) ≠ 0 := by positivity
    push_cast
    exact mul_inv_cancel₀ hpos
  nlinarith [norm_nonneg (gf8GraphState W)]

lemma quadForm_permute {n : ℕ} (W : Fin n → Fin n → F8)
    (hsym : ∀ i j, W i j = W j i)
    (π : Equiv.Perm (Fin n)) (w : Config n 8) :
    quadForm W (permuteConfig π w) = quadForm (fun i j => W (π.symm i) (π.symm j)) w := by
  unfold quadForm permuteConfig
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun p _ => if π p.1 < π p.2 then (π p.1, π p.2) else (π p.2, π p.1))
    ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    have hne : π p.1 ≠ π p.2 := fun h => ne_of_lt hp (π.injective h)
    split_ifs with hlt
    · exact hlt
    · exact lt_of_le_of_ne (not_lt.mp hlt) hne.symm
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    split_ifs at heq with h1 h2 h2
    · exact Prod.ext (π.injective (congrArg Prod.fst heq)) (π.injective (congrArg Prod.snd heq))
    · have ha : p₁.1 = p₂.2 := π.injective (congrArg Prod.fst heq)
      have hb : p₁.2 = p₂.1 := π.injective (congrArg Prod.snd heq)
      have : p₁.1 < p₁.2 := hp₁
      have : p₂.1 < p₂.2 := hp₂
      omega
    · have ha : p₁.2 = p₂.1 := π.injective (congrArg Prod.fst heq)
      have hb : p₁.1 = p₂.2 := π.injective (congrArg Prod.snd heq)
      have : p₁.1 < p₁.2 := hp₁
      have : p₂.1 < p₂.2 := hp₂
      omega
    · exact Prod.ext (π.injective (congrArg Prod.snd heq)) (π.injective (congrArg Prod.fst heq))
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    have hne : π.symm q.1 ≠ π.symm q.2 := fun h => ne_of_lt hq (π.symm.injective h)
    by_cases hlt : π.symm q.1 < π.symm q.2
    · refine ⟨(π.symm q.1, π.symm q.2), by simp [hlt], ?_⟩
      simp [hq]
    · have hgt : π.symm q.2 < π.symm q.1 := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
      refine ⟨(π.symm q.2, π.symm q.1), by simp [hgt], ?_⟩
      have hnot : ¬ (q.2 < q.1) := not_lt.mpr (le_of_lt hq)
      simp [hnot]
  · intro p hp
    split_ifs with hlt
    · simp
    · simp only [Equiv.symm_apply_apply]
      rw [hsym p.2 p.1]
      ring

lemma quadForm_combineFirst {n m : ℕ} (hm : m ≤ n) (W : Fin n → Fin n → F8)
    (x : Config m 8) (z : Config (n - m) 8) :
    quadForm W (combineFirst m hm x z) =
      (∑ i : Fin m, ∑ j : Fin m,
        if i < j then W (leftIndex hm i) (leftIndex hm j) * F8.ofFin (x i) * F8.ofFin (x j) else 0) +
      (∑ j : Fin (n - m),
        (∑ i : Fin m, W (leftIndex hm i) (rightIndex hm j) * F8.ofFin (x i)) * F8.ofFin (z j)) +
      (∑ j₁ : Fin (n - m), ∑ j₂ : Fin (n - m),
        if j₁ < j₂ then W (rightIndex hm j₁) (rightIndex hm j₂) * F8.ofFin (z j₁) * F8.ofFin (z j₂) else 0) := by
  let e : Fin m ⊕ Fin (n - m) ≃ Fin n :=
    { toFun := Sum.elim (leftIndex hm) (rightIndex hm)
      invFun := fun i =>
        if hi : i.1 < m then Sum.inl ⟨i.1, hi⟩
        else Sum.inr ⟨i.1 - m, by omega⟩
      left_inv := by
        rintro (i | j)
        · simp [leftIndex, i.2]
        · have hnot : ¬ (m + j.1 < m) := by omega
          simp [rightIndex, hnot]
      right_inv := by
        intro i
        by_cases hi : i.1 < m
        · simp [hi, leftIndex]
        · simp only [hi, ↓reduceDIte, Sum.elim_inr, rightIndex]
          ext; dsimp; omega }
  have hcombine_l : ∀ i : Fin m, combineFirst m hm x z (leftIndex hm i) = x i := by
    intro i; simp [combineFirst, leftIndex, i.2]
  have hcombine_r : ∀ j : Fin (n - m), combineFirst m hm x z (rightIndex hm j) = z j := by
    intro j; have hnot : ¬ (m + j.1 < m) := by omega
    simp only [combineFirst, rightIndex, hnot, ↓reduceDIte]
    congr 1; ext; dsimp; omega
  unfold quadForm
  have hsum_e : ∀ (f : Fin n → F8), (∑ a : Fin n, f a) = ∑ a : Fin m ⊕ Fin (n - m), f (e a) :=
    fun f => (Fintype.sum_equiv e (fun a => f (e a)) f (fun _ => rfl)).symm
  rw [hsum_e]
  simp_rw [hsum_e]
  simp only [Fintype.sum_sum_type]
  have hll : ∀ i₁ i₂ : Fin m, (leftIndex hm i₁ < leftIndex hm i₂) ↔ (i₁ < i₂) :=
    fun _ _ => Iff.rfl
  have hlr : ∀ (i : Fin m) (j : Fin (n - m)), leftIndex hm i < rightIndex hm j :=
    fun i j => show i.1 < m + j.1 by omega
  have hrl : ∀ (j : Fin (n - m)) (i : Fin m), ¬ (rightIndex hm j < leftIndex hm i) :=
    fun j i => show ¬ (m + j.1 < i.1) by omega
  have hrr : ∀ j₁ j₂ : Fin (n - m), (rightIndex hm j₁ < rightIndex hm j₂) ↔ (j₁ < j₂) :=
    fun j₁ j₂ => show (m + j₁.1 < m + j₂.1) ↔ (j₁.1 < j₂.1) by omega
  simp only [e, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr,
    hcombine_l, hcombine_r, hll, hlr, hrl, hrr, ↓reduceIte, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_add_distrib]
  congr 1; congr 1
  rw [Finset.sum_comm]
  congr 1; ext j
  rw [Finset.sum_mul]

theorem gf8GraphState_isAME {n : ℕ} (W : Fin n → Fin n → F8)
    (hsym : ∀ i j, W i j = W j i)
    (hinj : ∀ S : Finset (Fin n), S.card = n / 2 →
      ∀ d : Fin n → F8, (∀ r, r ∉ S → ∑ c ∈ S, W r c * d c = 0) → ∀ c ∈ S, d c = 0) :
    IsAME (gf8GraphState W) := by
  refine ⟨gf8GraphState_isNormalized W, ?_⟩
  intro π
  set m := n / 2
  have hm : m ≤ n := Nat.div_le_self n 2
  set W' : Fin n → Fin n → F8 := fun i j => W (π.symm i) (π.symm j)
  have hperm : permuteState π (gf8GraphState W) = gf8GraphState W' := by
    ext w
    change (Real.sqrt (((8 : ℝ) ^ n)⁻¹) : ℂ) * F8.sign (quadForm W (permuteConfig π w)) =
      (Real.sqrt (((8 : ℝ) ^ n)⁻¹) : ℂ) * F8.sign (quadForm W' w)
    rw [quadForm_permute W hsym π w]
  rw [HasMaximallyMixedFirstReduction, hperm]
  ext x y
  unfold reducedDensityFirst maximallyMixed
  have hcoeff : (Real.sqrt (((8 : ℝ) ^ n)⁻¹) : ℂ) * star (Real.sqrt (((8 : ℝ) ^ n)⁻¹) : ℂ) =
      (((8 : ℂ) ^ n)⁻¹) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by positivity)]
    push_cast; rfl
  let QA : Config m 8 → F8 := fun u =>
    ∑ i : Fin m, ∑ j : Fin m,
      if i < j then W' (leftIndex hm i) (leftIndex hm j) * F8.ofFin (u i) * F8.ofFin (u j) else 0
  let v : Fin (n - m) → F8 := fun j =>
    ∑ i : Fin m, W' (leftIndex hm i) (rightIndex hm j) * (F8.ofFin (x i) + F8.ofFin (y i))
  have hsummand : ∀ z : Config (n - m) 8,
      (gf8GraphState W') (combineFirst m hm x z) *
        star ((gf8GraphState W') (combineFirst m hm y z)) =
      (((8 : ℂ) ^ n)⁻¹) * F8.sign (QA x + QA y) *
        F8.sign (∑ j : Fin (n - m), v j * F8.ofFin (z j)) := by
    intro z
    change ((Real.sqrt (((8 : ℝ) ^ n)⁻¹) : ℂ) * F8.sign (quadForm W' (combineFirst m hm x z))) *
        star ((Real.sqrt (((8 : ℝ) ^ n)⁻¹) : ℂ) * F8.sign (quadForm W' (combineFirst m hm y z))) = _
    rw [star_mul, F8.sign_star]
    have hmul : ((Real.sqrt (((8 : ℝ) ^ n)⁻¹) : ℂ) * F8.sign (quadForm W' (combineFirst m hm x z))) *
        (F8.sign (quadForm W' (combineFirst m hm y z)) * star (Real.sqrt (((8 : ℝ) ^ n)⁻¹) : ℂ)) =
        ((Real.sqrt (((8 : ℝ) ^ n)⁻¹) : ℂ) * star (Real.sqrt (((8 : ℝ) ^ n)⁻¹) : ℂ)) *
        (F8.sign (quadForm W' (combineFirst m hm x z)) * F8.sign (quadForm W' (combineFirst m hm y z))) := by
      ring
    rw [hmul, hcoeff, ← F8.sign_add, mul_assoc, ← F8.sign_add]
    congr 2
    rw [quadForm_combineFirst hm W' x z, quadForm_combineFirst hm W' y z]
    have hcross :
        (∑ j : Fin (n - m), (∑ i : Fin m, W' (leftIndex hm i) (rightIndex hm j) * F8.ofFin (x i)) * F8.ofFin (z j)) +
        (∑ j : Fin (n - m), (∑ i : Fin m, W' (leftIndex hm i) (rightIndex hm j) * F8.ofFin (y i)) * F8.ofFin (z j)) =
        ∑ j : Fin (n - m), v j * F8.ofFin (z j) := by
      rw [← Finset.sum_add_distrib]
      congr 1; ext j
      rw [← add_mul, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro i _; ring
    set QT := ∑ j₁ : Fin (n - m), ∑ j₂ : Fin (n - m),
      if j₁ < j₂ then W' (rightIndex hm j₁) (rightIndex hm j₂) * F8.ofFin (z j₁) * F8.ofFin (z j₂) else 0
    calc (QA x + (∑ j : Fin (n - m), (∑ i : Fin m, W' (leftIndex hm i) (rightIndex hm j) * F8.ofFin (x i)) * F8.ofFin (z j)) + QT) +
         (QA y + (∑ j : Fin (n - m), (∑ i : Fin m, W' (leftIndex hm i) (rightIndex hm j) * F8.ofFin (y i)) * F8.ofFin (z j)) + QT)
        = (QA x + QA y) +
          ((∑ j : Fin (n - m), (∑ i : Fin m, W' (leftIndex hm i) (rightIndex hm j) * F8.ofFin (x i)) * F8.ofFin (z j)) +
           (∑ j : Fin (n - m), (∑ i : Fin m, W' (leftIndex hm i) (rightIndex hm j) * F8.ofFin (y i)) * F8.ofFin (z j))) +
          (QT + QT) := by ring
      _ = (QA x + QA y) + (∑ j : Fin (n - m), v j * F8.ofFin (z j)) := by
          rw [hcross, F8.add_self_eq_zero QT, add_zero]
  have hsum_rew :
      (∑ z : Config (n - m) 8,
        (gf8GraphState W') (combineFirst m hm x z) *
          star ((gf8GraphState W') (combineFirst m hm y z))) =
      ∑ z : Config (n - m) 8,
        (((8 : ℂ) ^ n)⁻¹) * F8.sign (QA x + QA y) *
          F8.sign (∑ j : Fin (n - m), v j * F8.ofFin (z j)) :=
    Finset.sum_congr rfl (fun z _ => hsummand z)
  rw [hsum_rew, ← Finset.mul_sum, F8.prod_sum_sign_mul v]
  have hv_iff : (∀ j : Fin (n - m), v j = 0) ↔ x = y := by
    constructor
    · intro hv
      let fL : Fin m → Fin n := fun i => π.symm (leftIndex hm i)
      have hfL_inj : Function.Injective fL := by
        intro i₁ i₂ h
        have h' := π.symm.injective h
        exact Fin.ext (congrArg (fun x : Fin n => x.1) h')
      let S : Finset (Fin n) := Finset.univ.image fL
      have hScard : S.card = m := by
        rw [Finset.card_image_of_injective _ hfL_inj, Finset.card_univ, Fintype.card_fin]
      let d : Fin n → F8 := fun c =>
        if hc : (π c).1 < m then F8.ofFin (x ⟨(π c).1, hc⟩) + F8.ofFin (y ⟨(π c).1, hc⟩) else 0
      have hd_on_fL : ∀ i : Fin m, d (fL i) = F8.ofFin (x i) + F8.ofFin (y i) := by
        intro i
        have hi : (π (fL i)).1 = i.1 := by simp [fL, leftIndex]
        simp only [d, hi, i.2, ↓reduceDIte]
        rfl
      have hzero : ∀ r, r ∉ S → ∑ c ∈ S, W r c * d c = 0 := by
        intro r hr
        have hr_ge : ¬ ((π r).1 < m) := by
          intro hlt
          apply hr
          rw [Finset.mem_image]
          refine ⟨⟨(π r).1, hlt⟩, Finset.mem_univ _, ?_⟩
          apply π.injective
          simp [fL, leftIndex]
        let j : Fin (n - m) := ⟨(π r).1 - m, by omega⟩
        have hr_eq : r = π.symm (rightIndex hm j) := by
          apply π.injective
          ext; simp [rightIndex, j]; omega
        rw [Finset.sum_image (fun a _ b _ h => hfL_inj h)]
        have heq : (∑ i : Fin m, W r (fL i) * d (fL i)) = v j := by
          congr 1; ext i
          rw [hd_on_fL i, hr_eq]
          change W (π.symm (rightIndex hm j)) (π.symm (leftIndex hm i)) * _ =
            W (π.symm (leftIndex hm i)) (π.symm (rightIndex hm j)) * _
          rw [hsym]
        rw [heq]
        exact hv j
      have hall := hinj S hScard d hzero
      ext i
      have hdi : d (fL i) = 0 := hall (fL i) (Finset.mem_image_of_mem fL (Finset.mem_univ i))
      rw [hd_on_fL i] at hdi
      have hof : F8.ofFin (x i) = F8.ofFin (y i) := F8.eq_of_add_eq_zero hdi
      have hx_eq : F8.toFin (F8.ofFin (x i)) = x i := F8.equivFin.right_inv (x i)
      have hy_eq : F8.toFin (F8.ofFin (y i)) = y i := F8.equivFin.right_inv (y i)
      have hfin : x i = y i := by rw [← hx_eq, ← hy_eq, hof]
      exact congrArg Fin.val hfin
    · intro hxy j
      subst hxy
      simp [v, F8.add_self_eq_zero]
  simp only [hv_iff, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, F8.add_self_eq_zero, F8.sign_zero, mul_one]
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have hsplit : (8 : ℂ) ^ n = (8 : ℂ) ^ m * (8 : ℂ) ^ (n - m) := by
      rw [← pow_add, Nat.add_sub_of_le hm]
    have h8nm : (8 : ℂ) ^ (n - m) ≠ 0 := pow_ne_zero (n - m) (by norm_num)
    rw [hsplit, mul_inv, mul_assoc, inv_mul_cancel₀ h8nm, mul_one]
    push_cast; rfl
  · simp [hxy]

/-! ## Section 3: Circulant Orbit Coverage via Pigeonhole + Explicit Left-Inverse Certificates -/

/-- Cyclic shift `+s (mod n)` on `Fin n`. -/
def rotFin {n : ℕ} (hn : 0 < n) (s : Fin n) (i : Fin n) : Fin n :=
  ⟨(i.1 + s.1) % n, Nat.mod_lt _ hn⟩

def rotEquiv {n : ℕ} (hn : 0 < n) (s : Fin n) : Equiv.Perm (Fin n) where
  toFun := rotFin hn s
  invFun := rotFin hn ⟨(n - s.1) % n, Nat.mod_lt _ hn⟩
  left_inv i := by
    ext
    dsimp [rotFin]
    simp only [Nat.mod_add_mod, Nat.add_mod_mod]
    rw [Nat.add_assoc, Nat.add_sub_of_le (le_of_lt s.2), Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
  right_inv i := by
    ext
    dsimp [rotFin]
    simp only [Nat.mod_add_mod, Nat.add_mod_mod]
    rw [Nat.add_assoc, Nat.sub_add_cancel (le_of_lt s.2), Nat.add_mod_right, Nat.mod_eq_of_lt i.2]

lemma rotFin_injective {n : ℕ} (hn : 0 < n) (s : Fin n) : Function.Injective (rotFin hn s) :=
  fun _ _ h => (rotEquiv hn s).injective h

/-- Elementary sum bound: `∑ i ∈ s, 2 ^ i < 2 ^ k` if every element of `s` is `< k`. -/
private lemma sum_two_pow_lt {s : Finset ℕ} {k : ℕ} (h : ∀ x ∈ s, x < k) :
    ∑ x ∈ s, 2 ^ x < 2 ^ k := by
  have hsub : s ⊆ Finset.range k := fun x hx => Finset.mem_range.mpr (h x hx)
  calc ∑ x ∈ s, 2 ^ x ≤ ∑ x ∈ Finset.range k, 2 ^ x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    _ < 2 ^ k := by
        clear h hsub s
        induction k with
        | zero => simp
        | succ k ih =>
            rw [Finset.sum_range_succ, pow_succ, mul_two]
            exact Nat.add_lt_add_right ih (2 ^ k)

/-- Bitmask `∑ i ∈ S, 2^{i.val}` uniquely determines `S : Finset (Fin n)`. -/
def subsetMask {n : ℕ} (S : Finset (Fin n)) : ℕ :=
  ∑ i ∈ S, 2 ^ i.1

lemma subsetMask_injective {n : ℕ} : Function.Injective (@subsetMask n) := by
  classical
  intro S₁ S₂ h
  by_contra hne
  let D : Finset ℕ := (S₁.image Fin.val \ S₂.image Fin.val) ∪ (S₂.image Fin.val \ S₁.image Fin.val)
  have hDne : D.Nonempty := by
    by_contra hE
    rw [Finset.not_nonempty_iff_eq_empty] at hE
    apply hne; ext x
    have h1 : x.1 ∈ S₁.image Fin.val ↔ x.1 ∈ S₂.image Fin.val := by
      constructor
      · intro hx1; by_contra hx2
        have : x.1 ∈ D := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx1, hx2⟩)
        rw [hE] at this; exact Finset.notMem_empty _ this
      · intro hx2; by_contra hx1
        have : x.1 ∈ D := Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx2, hx1⟩)
        rw [hE] at this; exact Finset.notMem_empty _ this
    constructor
    · intro hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (h1.mp (Finset.mem_image_of_mem Fin.val hx))
      exact (Fin.ext hyx) ▸ hy
    · intro hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (h1.mpr (Finset.mem_image_of_mem Fin.val hx))
      exact (Fin.ext hyx) ▸ hy
  let k := D.max' hDne
  have hk_mem : k ∈ D := Finset.max'_mem D hDne
  have hI1 : subsetMask S₁ = ∑ x ∈ S₁.image Fin.val, 2 ^ x := by
    unfold subsetMask; symm
    exact Finset.sum_image (fun a _ b _ hab => Fin.ext hab)
  have hI2 : subsetMask S₂ = ∑ x ∈ S₂.image Fin.val, 2 ^ x := by
    unfold subsetMask; symm
    exact Finset.sum_image (fun a _ b _ hab => Fin.ext hab)
  let I₁ := S₁.image Fin.val
  let I₂ := S₂.image Fin.val
  have hsum_eq : ∑ x ∈ I₁ \ I₂, 2 ^ x = ∑ x ∈ I₂ \ I₁, 2 ^ x := by
    have h1 : (∑ x ∈ I₁ \ I₂, 2 ^ x) + (∑ x ∈ I₁ ∩ I₂, 2 ^ x) = ∑ x ∈ I₁, 2 ^ x := by
      have := Finset.sum_sdiff (Finset.inter_subset_left (s₁ := I₁) (s₂ := I₂)) (f := fun x => 2 ^ x)
      rwa [Finset.sdiff_inter_self_left] at this
    have h2 : (∑ x ∈ I₂ \ I₁, 2 ^ x) + (∑ x ∈ I₂ ∩ I₁, 2 ^ x) = ∑ x ∈ I₂, 2 ^ x := by
      have := Finset.sum_sdiff (Finset.inter_subset_left (s₁ := I₂) (s₂ := I₁)) (f := fun x => 2 ^ x)
      rwa [Finset.sdiff_inter_self_left] at this
    rw [hI1, hI2, ← h1, ← h2, Finset.inter_comm I₂ I₁] at h
    omega
  -- One of `I1 \ I2`, `I2 \ I1` contains `k` (so sum >= 2^k), the other has all elements < k (sum < 2^k)
  rcases Finset.mem_union.mp hk_mem with hk1 | hk2
  · have hge : 2 ^ k ≤ ∑ x ∈ I₁ \ I₂, 2 ^ x :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hk1
    have hlt : ∑ x ∈ I₂ \ I₁, 2 ^ x < 2 ^ k := by
      refine sum_two_pow_lt fun x hx => ?_
      have hxD : x ∈ D := Finset.mem_union_right _ hx
      have hle : x ≤ k := Finset.le_max' D x hxD
      have hneq : x ≠ k := fun hxk => by
        subst hxk
        exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hk1).1
      omega
    omega
  · have hge : 2 ^ k ≤ ∑ x ∈ I₂ \ I₁, 2 ^ x :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hk2
    have hlt : ∑ x ∈ I₁ \ I₂, 2 ^ x < 2 ^ k := by
      refine sum_two_pow_lt fun x hx => ?_
      have hxD : x ∈ D := Finset.mem_union_left _ hx
      have hle : x ≤ k := Finset.le_max' D x hxD
      have hneq : x ≠ k := fun hxk => by
        subst hxk
        exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hk2).1
      omega
    omega

/-- When `gcd(m, n) = 1`, no `m`-subset of `Fin n` is fixed by a nontrivial cyclic shift. -/
lemma rot_ne_self_of_coprime {n m : ℕ} (hn : 0 < n) (hcop : Nat.Coprime m n)
    (S : Finset (Fin n)) (hcard : S.card = m) (s : Fin n) (hs : s.1 ≠ 0) :
    S.image (rotFin hn s) ≠ S := by
  intro heq
  have hsum : (∑ x ∈ S, (x.1 : ZMod n)) = ∑ x ∈ S.image (rotFin hn s), (x.1 : ZMod n) := by
    rw [heq]
  rw [Finset.sum_image (fun a _ b _ hab => rotFin_injective hn s hab)] at hsum
  have hshift : (∑ x ∈ S, ((rotFin hn s x).1 : ZMod n)) =
      (∑ x ∈ S, (x.1 : ZMod n)) + (m : ZMod n) * (s.1 : ZMod n) := by
    have hpt : ∀ x : Fin n, ((rotFin hn s x).1 : ZMod n) = (x.1 : ZMod n) + (s.1 : ZMod n) := by
      intro x
      simp only [rotFin, ZMod.natCast_mod, Nat.cast_add]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, hcard, nsmul_eq_mul]
  rw [hshift] at hsum
  have hms : ((m * s.1 : ℕ) : ZMod n) = 0 := by
    push_cast
    have h0 : (∑ x ∈ S, (x.1 : ZMod n)) + (m : ZMod n) * (s.1 : ZMod n) =
        (∑ x ∈ S, (x.1 : ZMod n)) + 0 := by simpa using hsum.symm
    exact add_left_cancel h0
  have hdvd : n ∣ m * s.1 := (ZMod.natCast_eq_zero_iff (m * s.1) n).mp hms
  have hns : n ∣ s.1 := hcop.symm.dvd_of_dvd_mul_left hdvd
  have hle : n ≤ s.1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hs) hns
  omega

/-- A single canonical left-inverse certificate for a `C_n` circulant cut `(A, T)`. -/
structure CutCert where
  A : List ℕ
  T : List ℕ
  L : List (List F8)
  deriving Repr

/-- Fast pure-kernel `Bool` verifier for one certificate `(A, T, L)` against circulant `row0`. -/
def listMask (A : List ℕ) : ℕ :=
  A.foldl (fun acc x => acc + 2 ^ x) 0

def rotListMask (n s : ℕ) (A : List ℕ) : ℕ :=
  A.foldl (fun acc x => acc + 2 ^ ((x + s) % n)) 0

def isStrictSortedLt (n : ℕ) : List ℕ → Bool
  | [] => true
  | [x] => decide (x < n)
  | x :: y :: rest => decide (x < y) && isStrictSortedLt n (y :: rest)

def isDisjointSorted (xs ys : List ℕ) : Bool :=
  xs.all fun x => ys.all fun y => x != y

def isMinimalRot (n : ℕ) (A : List ℕ) : Bool :=
  let m0 := listMask A
  (List.range (n - 1)).all fun k => decide (m0 < rotListMask n (k + 1) A)

def circEntry (n : ℕ) (row0 : List F8) (r c : ℕ) : F8 :=
  row0.getD ((c + n - r) % n) F8.f0

def dotRow (n : ℕ) (row0 : List F8) (lrow : List F8) (T : List ℕ) (colA : ℕ) : F8 :=
  (lrow.zip T).foldl (fun acc p => F8.add acc (F8.mul p.1 (circEntry n row0 p.2 colA))) F8.f0

def checkLeftInv (n : ℕ) (row0 : List F8) (c : CutCert) : Bool :=
  (c.L.length == c.A.length) &&
  (c.L.zipIdx.all fun (lrow, p) =>
    (lrow.length == c.T.length) &&
    (c.A.zipIdx.all fun (colA, q) =>
      let got := dotRow n row0 lrow c.T colA
      let want := if p == q then F8.f1 else F8.f0
      got == want))

def checkOneCert (n m : ℕ) (row0 : List F8) (c : CutCert) : Bool :=
  (c.A.length == m) &&
  (c.T.length == n - m) &&
  isStrictSortedLt n c.A &&
  isStrictSortedLt n c.T &&
  isDisjointSorted c.A c.T &&
  isMinimalRot n c.A &&
  checkLeftInv n row0 c

def checkCertListMasksStrict : List CutCert → Bool
  | [] => true
  | [_] => true
  | c₁ :: c₂ :: rest => decide (listMask c₁.A < listMask c₂.A) && checkCertListMasksStrict (c₂ :: rest)

/-! ## Section 4: Soundness Proofs Connecting `Bool` Checkers to `gf8GraphState_isAME` -/

private lemma foldl_add_init {α : Type*} (f : α → ℕ) (l : List α) (init : ℕ) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      omega

private lemma isStrictSortedLt_props {n : ℕ} {l : List ℕ} (h : isStrictSortedLt n l = true) :
    l.Nodup ∧ (∀ x ∈ l, x < n) ∧ l.Pairwise (· < ·) := by
  induction l with
  | nil => simp
  | cons a t ih =>
      cases t with
      | nil =>
          simp only [isStrictSortedLt, decide_eq_true_eq] at h
          exact ⟨List.nodup_singleton a, fun x hx => by simpa [List.mem_singleton.mp hx] using h,
            List.pairwise_singleton _ _⟩
      | cons b rest =>
          simp only [isStrictSortedLt, Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨hnd, hlt, hpw⟩ := ih h.2
          have hab : a < b := h.1
          have ha_lt_all : ∀ x ∈ b :: rest, a < x := by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact hab
            · exact lt_trans hab ((List.pairwise_cons.mp hpw).1 x hx')
          refine ⟨List.nodup_cons.mpr ⟨fun ha => Nat.lt_irrefl a (ha_lt_all a ha), hnd⟩, ?_, ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact lt_trans hab (hlt b (List.mem_cons_self ..))
            · exact hlt x hx'
          · exact List.pairwise_cons.mpr ⟨ha_lt_all, hpw⟩

private lemma isDisjointSorted_sound {xs ys : List ℕ}
    (_hxs : xs.Pairwise (· < ·)) (_hys : ys.Pairwise (· < ·))
    (hd : isDisjointSorted xs ys = true) : ∀ a ∈ xs, a ∉ ys := by
  simp only [isDisjointSorted, List.all_eq_true, bne_iff_ne, ne_eq] at hd
  intro a ha hay
  exact hd a ha a hay rfl

private def listToFinset {n : ℕ} (l : List ℕ) (hlt : ∀ x ∈ l, x < n) : Finset (Fin n) :=
  (l.attach.map fun ⟨x, hx⟩ => (⟨x, hlt x hx⟩ : Fin n)).toFinset

private lemma mem_listToFinset {n : ℕ} {l : List ℕ} (hlt : ∀ x ∈ l, x < n) (i : Fin n) :
    i ∈ listToFinset l hlt ↔ i.1 ∈ l := by
  unfold listToFinset
  simp only [List.mem_toFinset, List.mem_map, List.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact hx
  · intro hi; exact ⟨i.1, hi, Fin.ext rfl⟩

private lemma card_listToFinset {n : ℕ} {l : List ℕ} (hnd : l.Nodup) (hlt : ∀ x ∈ l, x < n) :
    (listToFinset l hlt).card = l.length := by
  unfold listToFinset
  have hnd' : (l.attach.map fun ⟨x, hx⟩ => (⟨x, hlt x hx⟩ : Fin n)).Nodup := by
    rw [List.nodup_map_iff_inj_on (List.nodup_attach.mpr hnd)]
    intro ⟨a, ha⟩ _ ⟨b, hb⟩ _ hab
    exact Subtype.ext (congrArg Fin.val hab)
  rw [List.toFinset_card_of_nodup hnd', List.length_map, List.length_attach]

private lemma subsetMask_listToFinset {n : ℕ} {l : List ℕ} (hnd : l.Nodup) (hlt : ∀ x ∈ l, x < n) :
    subsetMask (listToFinset l hlt) = listMask l := by
  unfold subsetMask listMask
  rw [foldl_add_init, zero_add]
  unfold listToFinset
  have hnd' : (l.attach.map fun ⟨x, hx⟩ => (⟨x, hlt x hx⟩ : Fin n)).Nodup := by
    rw [List.nodup_map_iff_inj_on (List.nodup_attach.mpr hnd)]
    intro ⟨a, ha⟩ _ ⟨b, hb⟩ _ hab
    exact Subtype.ext (congrArg Fin.val hab)
  rw [List.sum_toFinset _ hnd', List.map_map]
  congr 1
  have hcomp : ((fun i : Fin n => 2 ^ i.1) ∘ fun (p : {x // x ∈ l}) => (⟨p.1, hlt p.1 p.2⟩ : Fin n)) =
      fun p => 2 ^ p.1 := rfl
  rw [hcomp]
  exact List.map_attach_eq_pmap.trans (by simp [List.pmap_eq_map])

private lemma subsetMask_rot_listToFinset {n : ℕ} (hn : 0 < n) {l : List ℕ}
    (hnd : l.Nodup) (hlt : ∀ x ∈ l, x < n) (s : Fin n) :
    subsetMask ((listToFinset l hlt).image (rotFin hn s)) = rotListMask n s.1 l := by
  unfold subsetMask rotListMask
  rw [foldl_add_init, zero_add]
  rw [Finset.sum_image (fun a _ b _ hab => rotFin_injective hn s hab)]
  unfold listToFinset
  have hnd' : (l.attach.map fun ⟨x, hx⟩ => (⟨x, hlt x hx⟩ : Fin n)).Nodup := by
    rw [List.nodup_map_iff_inj_on (List.nodup_attach.mpr hnd)]
    intro ⟨a, ha⟩ _ ⟨b, hb⟩ _ hab
    exact Subtype.ext (congrArg Fin.val hab)
  rw [List.sum_toFinset _ hnd', List.map_map]
  congr 1
  have hcomp : ((fun i : Fin n => 2 ^ (rotFin hn s i).1) ∘
      fun (p : {x // x ∈ l}) => (⟨p.1, hlt p.1 p.2⟩ : Fin n)) =
      fun p => 2 ^ ((p.1 + s.1) % n) := rfl
  rw [hcomp]
  exact List.map_attach_eq_pmap.trans (by simp [List.pmap_eq_map])

private lemma foldl_F8_add_init {α : Type*} (f : α → F8) (l : List α) (init : F8) :
    l.foldl (fun acc x => F8.add acc (f x)) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      change init + f a + (t.map f).sum = init + (f a + (t.map f).sum)
      rw [add_assoc]

/-- Sum over a `Nodup` list equals sum over its `Finset` image. -/
private lemma sum_listToFinset {n : ℕ} {l : List ℕ} (hnd : l.Nodup) (hlt : ∀ x ∈ l, x < n)
    (g : ℕ → F8) :
    (∑ col ∈ listToFinset l hlt, g col.1) = (l.map g).sum := by
  unfold listToFinset
  have hnd' : (l.attach.map fun ⟨x, hx⟩ => (⟨x, hlt x hx⟩ : Fin n)).Nodup := by
    rw [List.nodup_map_iff_inj_on (List.nodup_attach.mpr hnd)]
    intro ⟨a, ha⟩ _ ⟨b, hb⟩ _ hab
    exact Subtype.ext (congrArg Fin.val hab)
  rw [List.sum_toFinset _ hnd', List.map_map]
  congr 1
  have hcomp : ((fun col : Fin n => g col.1) ∘ fun (p : {x // x ∈ l}) => (⟨p.1, hlt p.1 p.2⟩ : Fin n)) =
      fun p => g p.1 := rfl
  rw [hcomp]
  exact List.map_attach_eq_pmap.trans (by simp [List.pmap_eq_map])

private lemma list_sum_mul {α : Type*} (l : List α) (f : α → F8) (c : F8) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih, mul_add]

private lemma map_fst_zipIdx {α : Type*} (l : List α) (k : ℕ) :
    (l.zipIdx k).map Prod.fst = l := by
  induction l generalizing k with
  | nil => rfl
  | cons a t ih => simp [List.zipIdx_cons, ih]

private lemma list_sum_comm {α β : Type*} (l₁ : List α) (l₂ : List β) (f : α → β → F8) :
    (l₁.map fun a => (l₂.map fun b => f a b).sum).sum =
      (l₂.map fun b => (l₁.map fun a => f a b).sum).sum := by
  induction l₁ with
  | nil =>
      simp only [List.map_nil, List.sum_nil]
      induction l₂ with
      | nil => rfl
      | cons b t ih => simp
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      clear ih
      induction l₂ with
      | nil => simp
      | cons b s ih2 =>
          simp only [List.map_cons, List.sum_cons]
          rw [← ih2]
          ring

private lemma list_sum_zero {α : Type*} (l : List α) (f : α → F8) (hf : ∀ x ∈ l, f x = 0) :
    (l.map f).sum = 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp [hf a (List.mem_cons_self ..), ih (fun x hx => hf x (List.mem_cons_of_mem a hx))]

private lemma list_sum_single {α : Type*} (l : List α) (p : ℕ) (hp : p < l.length) (f : ℕ → F8)
    (hother : ∀ q, q < l.length → q ≠ p → f q = 0) :
    (l.zipIdx.map fun (_, q) => f q).sum = f p := by
  suffices ∀ (l : List α) (off : ℕ) (p : ℕ), p < l.length →
      (∀ q, q < l.length → q ≠ p → f (off + q) = 0) →
      ((l.zipIdx off).map fun (_, q) => f q).sum = f (off + p) by
    simpa using this l 0 p hp (by simpa using hother)
  intro l
  induction l with
  | nil => intro _ _ hp; cases hp
  | cons a t ih =>
      intro off p hp ho
      simp only [List.zipIdx_cons, List.map_cons, List.sum_cons]
      cases p with
      | zero =>
          have htail : ((t.zipIdx (off + 1)).map fun (_, q) => f q).sum = 0 := by
            apply list_sum_zero
            intro ⟨x, q⟩ hxq
            have hxq' := List.mem_zipIdx hxq
            have hq_eq : off + (q - (off + 1) + 1) = q := by omega
            have h := ho (q - (off + 1) + 1) (by simp; omega) (by omega)
            rw [hq_eq] at h; exact h
          rw [htail, add_zero, add_zero]
      | succ p' =>
          have h0 : f (off + 0) = 0 := ho 0 (by simp) (by omega)
          rw [add_zero] at h0
          rw [h0, zero_add]
          have hih := ih (off + 1) p' (by simp at hp; omega) (fun q hq hne => by
            have := ho (q + 1) (by simp; omega) (by omega)
            simpa [Nat.add_assoc, Nat.add_comm 1 q] using this)
          simpa [Nat.add_assoc, Nat.add_comm 1 p'] using hih

/-- Left-inverse certificate soundness: `checkOneCert` implies kernel-injectivity on `listToFinset c.A`. -/
private lemma cert_implies_inj {n m : ℕ} (row0 : List F8) (c : CutCert)
    (hcert : checkOneCert n m row0 c = true) :
    let hA := isStrictSortedLt_props (by
      simp only [checkOneCert, Bool.and_eq_true] at hcert; exact hcert.1.1.1.1.2)
    let S := listToFinset c.A hA.2.1
    S.card = m ∧
    (∀ d : Fin n → F8,
      (∀ r, r ∉ S → ∑ col ∈ S, circEntry n row0 r.1 col.1 * d col = 0) →
      ∀ col ∈ S, d col = 0) := by
  simp only [checkOneCert, Bool.and_eq_true, beq_iff_eq] at hcert
  obtain ⟨⟨⟨⟨⟨⟨hAlen, hTlen⟩, hAsort⟩, hTsort⟩, hDisj⟩, _⟩, hLinv⟩ := hcert
  have hA := isStrictSortedLt_props hAsort
  have hT := isStrictSortedLt_props hTsort
  have hdisj := isDisjointSorted_sound hA.2.2 hT.2.2 hDisj
  set S := listToFinset c.A hA.2.1
  refine ⟨(card_listToFinset hA.1 hA.2.1).trans hAlen, ?_⟩
  intro d hzero col hcol
  let dNat : ℕ → F8 := fun a => if ha : a < n then d ⟨a, ha⟩ else 0
  have hdNat_eq : ∀ x : Fin n, dNat x.1 = d x := fun x => by simp [dNat, x.2]
  have hcol_mem : col.1 ∈ c.A := (mem_listToFinset hA.2.1 col).mp hcol
  obtain ⟨p, hp_lt, hp_eq⟩ := List.getElem_of_mem hcol_mem
  simp only [checkLeftInv, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hLinv
  obtain ⟨hLlen, hLall⟩ := hLinv
  have hpL : p < c.L.length := by omega
  have hrow_ok := hLall (c.L[p], p) (by
    rw [List.mem_iff_getElem]
    exact ⟨p, by simp [hpL], by simp⟩)
  obtain ⟨hlrow_len, hdots⟩ := hrow_ok
  set lrow := c.L[p]
  -- Every r ∈ c.T is outside S, so (c.A.map fun colA => W r colA * dNat colA).sum = 0
  have hT_row_zero : ∀ rt ∈ c.T,
      (c.A.map fun colA => circEntry n row0 rt colA * dNat colA).sum = 0 := by
    intro rt hrt
    have hrt_lt : rt < n := hT.2.1 rt hrt
    have hrt_notS : (⟨rt, hrt_lt⟩ : Fin n) ∉ S := by
      rw [mem_listToFinset]
      intro hmem
      exact hdisj rt hmem hrt
    have hz := hzero ⟨rt, hrt_lt⟩ hrt_notS
    have hrew : (∑ x ∈ S, circEntry n row0 rt x.1 * d x) =
        (c.A.map fun colA => circEntry n row0 rt colA * dNat colA).sum := by
      have h1 : (∑ x ∈ S, circEntry n row0 rt x.1 * d x) =
          ∑ x ∈ S, circEntry n row0 rt x.1 * dNat x.1 := by
        congr 1; ext x; rw [hdNat_eq]
      rw [h1]
      exact sum_listToFinset hA.1 hA.2.1 (fun colA => circEntry n row0 rt colA * dNat colA)
    rw [← hrew]; exact hz
  -- Weighted sum over (lrow.zip c.T) vanishes on LHS and equals d col on RHS!
  have hLHS : ((lrow.zip c.T).map fun lt =>
      (c.A.zipIdx.map fun (colA, _) => lt.1 * (circEntry n row0 lt.2 colA * dNat colA)).sum).sum = 0 := by
    apply list_sum_zero
    intro lt hlt
    have hrt : lt.2 ∈ c.T := (List.of_mem_zip hlt).2
    have hmap_eq : (c.A.zipIdx.map fun (colA, _) => lt.1 * (circEntry n row0 lt.2 colA * dNat colA)) =
        c.A.map fun colA => lt.1 * (circEntry n row0 lt.2 colA * dNat colA) := by
      have h1 : (c.A.zipIdx.map fun (colA, _) => lt.1 * (circEntry n row0 lt.2 colA * dNat colA)) =
          (c.A.zipIdx.map Prod.fst).map fun colA => lt.1 * (circEntry n row0 lt.2 colA * dNat colA) := by
        rw [List.map_map]; rfl
      rw [h1, map_fst_zipIdx]
    rw [hmap_eq, list_sum_mul, hT_row_zero lt.2 hrt, mul_zero]
  rw [list_sum_comm] at hLHS
  have hRHS : ((c.A.zipIdx).map fun (colA, q) =>
      ((lrow.zip c.T).map fun lt => lt.1 * (circEntry n row0 lt.2 colA * dNat colA)).sum).sum = d col := by
    have hterm : ∀ (colA q : ℕ), (colA, q) ∈ c.A.zipIdx →
        ((lrow.zip c.T).map fun lt => lt.1 * (circEntry n row0 lt.2 colA * dNat colA)).sum =
        (if p = q then F8.f1 else F8.f0) * dNat colA := by
      intro colA q hmem
      have hdot := hdots (colA, q) hmem
      simp only [dotRow] at hdot
      rw [foldl_F8_add_init] at hdot
      have hdot' : ((lrow.zip c.T).map fun p_1 => F8.mul p_1.1 (circEntry n row0 p_1.2 colA)).sum =
          if p = q then F8.f1 else F8.f0 := by
        change (0 : F8) + _ = _ at hdot
        rw [zero_add] at hdot
        exact hdot
      have hmul_out : ((lrow.zip c.T).map fun lt => lt.1 * (circEntry n row0 lt.2 colA * dNat colA)).sum =
          ((lrow.zip c.T).map fun lt => F8.mul lt.1 (circEntry n row0 lt.2 colA)).sum * dNat colA := by
        have hrew2 : ∀ lt : F8 × ℕ, lt.1 * (circEntry n row0 lt.2 colA * dNat colA) =
            dNat colA * F8.mul lt.1 (circEntry n row0 lt.2 colA) := fun lt => by
          change lt.1 * (circEntry n row0 lt.2 colA * dNat colA) =
            dNat colA * (lt.1 * circEntry n row0 lt.2 colA)
          ring
        simp_rw [hrew2, list_sum_mul]
        ring
      rw [hmul_out, hdot']
    have hmap_eq2 : ((c.A.zipIdx).map fun (colA, q) =>
        ((lrow.zip c.T).map fun lt => lt.1 * (circEntry n row0 lt.2 colA * dNat colA)).sum) =
        ((c.A.zipIdx).map fun (_, q) => (if p = q then F8.f1 else F8.f0) * dNat (c.A.getD q 0)) := by
      apply List.map_congr_left
      intro ⟨colA, q⟩ hmem
      dsimp only
      rw [hterm colA q hmem]
      have hmem' := List.mem_zipIdx hmem
      have hq_lt : q < c.A.length := by omega
      have hget : c.A.getD q 0 = colA := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq_lt]; simp [hmem'.2.2]
      rw [hget]
    rw [hmap_eq2]
    rw [list_sum_single c.A p hp_lt
      (fun q => (if p = q then F8.f1 else F8.f0) * dNat (c.A.getD q 0))
      (fun q _ hne => by simp only [hne.symm, ↓reduceIte]; exact F8.zero_mul' _)]
    simp only [↓reduceIte]
    have hgetp : c.A.getD p 0 = col.1 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp_lt]; simp [hp_eq]
    rw [hgetp, hdNat_eq]
    exact one_mul (d col)
  rw [hRHS] at hLHS
  exact hLHS

/-- Circulant entry invariance under simultaneous cyclic shift `+s (mod n)`. -/
private lemma circEntry_rot {n : ℕ} (hn : 0 < n) (row0 : List F8) (s r c : Fin n) :
    circEntry n row0 (rotFin hn s r).1 (rotFin hn s c).1 = circEntry n row0 r.1 c.1 := by
  unfold circEntry rotFin
  congr 1
  dsimp only
  have hr := r.2; have hc := c.2; have hs := s.2
  have hmod : ∀ a b : ℕ, a < n → b < n →
      (a + b) % n = if a + b < n then a + b else a + b - n := by
    intro a b ha hb
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hmod r.1 s.1 hr hs, hmod c.1 s.1 hc hs]
  split_ifs with h1 h2 h2
  · have : c.1 + s.1 + n - (r.1 + s.1) = c.1 + n - r.1 := by omega
    rw [this]
  · have : c.1 + s.1 + n - (r.1 + s.1 - n) = (c.1 + n - r.1) + n := by omega
    rw [this, Nat.add_mod_right]
  · have : c.1 + s.1 - n + n - (r.1 + s.1) = c.1 - r.1 := by omega
    rw [this]
    have : c.1 + n - r.1 = (c.1 - r.1) + n := by omega
    rw [this, Nat.add_mod_right]
  · have : c.1 + s.1 - n + n - (r.1 + s.1 - n) = c.1 + n - r.1 := by omega
    rw [this]

/-- Transfer kernel-injectivity along cyclic rotation `rotFin hn s`. -/
private lemma inj_rot {n : ℕ} (hn : 0 < n) (row0 : List F8) (S : Finset (Fin n)) (s : Fin n)
    (hinj : ∀ d : Fin n → F8,
      (∀ r, r ∉ S → ∑ col ∈ S, circEntry n row0 r.1 col.1 * d col = 0) →
      ∀ col ∈ S, d col = 0) :
    ∀ d : Fin n → F8,
      (∀ r, r ∉ S.image (rotFin hn s) →
        ∑ col ∈ S.image (rotFin hn s), circEntry n row0 r.1 col.1 * d col = 0) →
      ∀ col ∈ S.image (rotFin hn s), d col = 0 := by
  intro d hzero col hcol
  let d' : Fin n → F8 := fun x => d (rotFin hn s x)
  have hzero' : ∀ r, r ∉ S → ∑ x ∈ S, circEntry n row0 r.1 x.1 * d' x = 0 := by
    intro r hr
    have hr_rot : rotFin hn s r ∉ S.image (rotFin hn s) := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨a, ha, haeq⟩
      exact hr ((rotFin_injective hn s haeq) ▸ ha)
    have hz := hzero (rotFin hn s r) hr_rot
    rw [Finset.sum_image (fun a _ b _ hab => rotFin_injective hn s hab)] at hz
    have hrew : (∑ x ∈ S, circEntry n row0 (rotFin hn s r).1 (rotFin hn s x).1 * d (rotFin hn s x)) =
        ∑ x ∈ S, circEntry n row0 r.1 x.1 * d' x := by
      congr 1; ext x; rw [circEntry_rot hn row0 s r x]
    rw [← hrew]; exact hz
  rcases Finset.mem_image.mp hcol with ⟨a, ha, rfl⟩
  exact hinj d' hzero' a ha

private lemma checkCertListMasksStrict_lt {l : List CutCert}
    (h : checkCertListMasksStrict l = true) :
    l.Pairwise (fun c₁ c₂ => listMask c₁.A < listMask c₂.A) := by
  induction l with
  | nil => simp
  | cons a t ih =>
      cases t with
      | nil => exact List.pairwise_singleton _ _
      | cons b rest =>
          simp only [checkCertListMasksStrict, Bool.and_eq_true, decide_eq_true_eq] at h
          have hpw := ih h.2
          refine List.pairwise_cons.mpr ⟨?_, hpw⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact h.1
          · exact lt_trans h.1 ((List.pairwise_cons.mp hpw).1 x hx')

/-- Master Pigeonhole Theorem: a checked list of `C(n, n/2) / n` canonical orbit certificates
proves `ExistsAME n 8` for any `C_n`-circulant `row0` over `GF(8)` with `gcd(n/2, n) = 1`. -/
theorem existsAME_of_circulant_certs (n : ℕ) (hn : 0 < n) (hcop : Nat.Coprime (n / 2) n)
    (row0 : List F8)
    (hsym : ∀ i j : Fin n, circEntry n row0 i.1 j.1 = circEntry n row0 j.1 i.1)
    (certs : List CutCert)
    (hlen : certs.length * n = Nat.choose n (n / 2))
    (hstrict : checkCertListMasksStrict certs = true)
    (hall : certs.all (checkOneCert n (n / 2) row0) = true) :
    ExistsAME n 8 := by
  let W : Fin n → Fin n → F8 := fun i j => circEntry n row0 i.1 j.1
  refine ⟨gf8GraphState W, gf8GraphState_isAME W hsym ?_⟩
  -- Build the injective map (idx : Fin certs.length) × (s : Fin n) ↦ rotated canonical subset
  have hcert_at : ∀ idx : Fin certs.length, checkOneCert n (n / 2) row0 certs[idx.1] = true := by
    intro idx
    rw [List.all_eq_true] at hall
    exact hall certs[idx.1] (List.getElem_mem idx.2)
  let baseSet : Fin certs.length → Finset (Fin n) := fun idx =>
    let hc := hcert_at idx
    let hA := isStrictSortedLt_props (by
      simp only [checkOneCert, Bool.and_eq_true] at hc; exact hc.1.1.1.1.2)
    listToFinset certs[idx.1].A hA.2.1
  have hbase_card : ∀ idx : Fin certs.length, (baseSet idx).card = n / 2 := by
    intro idx
    exact (cert_implies_inj row0 certs[idx.1] (hcert_at idx)).1
  have hbase_mask : ∀ idx : Fin certs.length, subsetMask (baseSet idx) = listMask certs[idx.1].A := by
    intro idx
    have hc := hcert_at idx
    have hA := isStrictSortedLt_props (by
      simp only [checkOneCert, Bool.and_eq_true] at hc; exact hc.1.1.1.1.2)
    exact subsetMask_listToFinset hA.1 hA.2.1
  have hbase_min : ∀ (idx : Fin certs.length) (s : Fin n), s.1 ≠ 0 →
      subsetMask (baseSet idx) < subsetMask ((baseSet idx).image (rotFin hn s)) := by
    intro idx s hs
    have hc := hcert_at idx
    have hA := isStrictSortedLt_props (by
      simp only [checkOneCert, Bool.and_eq_true] at hc; exact hc.1.1.1.1.2)
    have hmin : isMinimalRot n certs[idx.1].A = true := by
      simp only [checkOneCert, Bool.and_eq_true] at hc; exact hc.1.2
    rw [hbase_mask idx, subsetMask_rot_listToFinset hn hA.1 hA.2.1 s]
    simp only [isMinimalRot, List.all_eq_true, decide_eq_true_eq] at hmin
    have hmem : s.1 - 1 ∈ List.range (n - 1) := by
      rw [List.mem_range]; omega
    have hlt := hmin (s.1 - 1) hmem
    have hadd : s.1 - 1 + 1 = s.1 := by omega
    simpa [hadd] using hlt
  have hbase_strict : ∀ i j : Fin certs.length, i < j →
      subsetMask (baseSet i) < subsetMask (baseSet j) := by
    intro i j hij
    rw [hbase_mask i, hbase_mask j]
    exact List.pairwise_iff_getElem.mp (checkCertListMasksStrict_lt hstrict) i.1 j.1 i.2 j.2 hij
  -- Define φ : Fin certs.length × Fin n → Finset (Fin n)
  let φ : Fin certs.length × Fin n → Finset (Fin n) :=
    fun p => (baseSet p.1).image (rotFin hn p.2)
  have hφ_card : ∀ p, (φ p).card = n / 2 := by
    intro ⟨idx, s⟩
    dsimp only [φ]
    rw [Finset.card_image_of_injective _ (rotFin_injective hn s), hbase_card idx]
  have hφ_inj : Function.Injective φ := by
    intro ⟨i₁, s₁⟩ ⟨i₂, s₂⟩ heq
    have hshift : ∀ (S : Finset (Fin n)) (a b : Fin n),
        (S.image (rotFin hn a)).image (rotFin hn b) =
        S.image (rotFin hn ⟨(a.1 + b.1) % n, Nat.mod_lt _ hn⟩) := by
      intro S a b
      rw [Finset.image_image]
      congr 1; ext x
      simp [rotFin, Nat.add_assoc, Nat.mod_add_mod]
    have hsame_idx : i₁ = i₂ := by
      by_contra hne
      -- Apply rotFin (-s₁) to both sides of heq: baseSet i₁ = (baseSet i₂).image (rotFin t)
      let t : Fin n := ⟨(s₂.1 + (n - s₁.1)) % n, Nat.mod_lt _ hn⟩
      have h12 : baseSet i₁ = (baseSet i₂).image (rotFin hn t) := by
        have h := congrArg (fun S => S.image (rotFin hn ⟨(n - s₁.1) % n, Nat.mod_lt _ hn⟩)) heq
        dsimp only [φ] at h
        rw [hshift, hshift] at h
        have hzero1 : (⟨(s₁.1 + (n - s₁.1) % n) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨0, hn⟩ := by
          ext; simp only [Nat.add_mod_mod]
          have : s₁.1 + (n - s₁.1) = n := by omega
          rw [this, Nat.mod_self]
        have ht_eq : (⟨(s₂.1 + (n - s₁.1) % n) % n, Nat.mod_lt _ hn⟩ : Fin n) = t := by
          ext; simp [t, Nat.add_mod_mod]
        rw [hzero1, ht_eq] at h
        have hid : (baseSet i₁).image (rotFin hn ⟨0, hn⟩) = baseSet i₁ := by
          ext x; simp [rotFin, Nat.mod_eq_of_lt]
        rw [hid] at h
        exact h
      -- Similarly baseSet i₂ = (baseSet i₁).image (rotFin t')
      let t' : Fin n := ⟨(s₁.1 + (n - s₂.1)) % n, Nat.mod_lt _ hn⟩
      have h21 : baseSet i₂ = (baseSet i₁).image (rotFin hn t') := by
        have h := congrArg (fun S => S.image (rotFin hn ⟨(n - s₂.1) % n, Nat.mod_lt _ hn⟩)) heq.symm
        dsimp only [φ] at h
        rw [hshift, hshift] at h
        have hzero2 : (⟨(s₂.1 + (n - s₂.1) % n) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨0, hn⟩ := by
          ext; simp only [Nat.add_mod_mod]
          have : s₂.1 + (n - s₂.1) = n := by omega
          rw [this, Nat.mod_self]
        have ht'_eq : (⟨(s₁.1 + (n - s₂.1) % n) % n, Nat.mod_lt _ hn⟩ : Fin n) = t' := by
          ext; simp [t', Nat.add_mod_mod]
        rw [hzero2, ht'_eq] at h
        have hid : (baseSet i₂).image (rotFin hn ⟨0, hn⟩) = baseSet i₂ := by
          ext x; simp [rotFin, Nat.mod_eq_of_lt]
        rw [hid] at h
        exact h
      -- Since i₁ ≠ i₂, compare subsetMask (baseSet i₁) and subsetMask (baseSet i₂)
      have hle1 : subsetMask (baseSet i₂) ≤ subsetMask (baseSet i₁) := by
        rw [h12]
        by_cases ht0 : t.1 = 0
        · have : (baseSet i₂).image (rotFin hn t) = baseSet i₂ := by
            ext x; simp [rotFin, ht0, Nat.mod_eq_of_lt]
          rw [this]
        · exact le_of_lt (hbase_min i₂ t ht0)
      have hle2 : subsetMask (baseSet i₁) ≤ subsetMask (baseSet i₂) := by
        rw [h21]
        by_cases ht0 : t'.1 = 0
        · have : (baseSet i₁).image (rotFin hn t') = baseSet i₁ := by
            ext x; simp [rotFin, ht0, Nat.mod_eq_of_lt]
          rw [this]
        · exact le_of_lt (hbase_min i₁ t' ht0)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hbase_strict i₁ i₂ hlt; omega
      · have := hbase_strict i₂ i₁ hgt; omega
    subst hsame_idx
    -- Now (baseSet i₁).image (rotFin s₁) = (baseSet i₁).image (rotFin s₂) => s₁ = s₂ by coprimality!
    have hsame_s : s₁ = s₂ := by
      by_contra hne
      let t : Fin n := ⟨(s₂.1 + (n - s₁.1)) % n, Nat.mod_lt _ hn⟩
      have ht_ne0 : t.1 ≠ 0 := by
        intro h0
        have hmod0 : (s₂.1 + (n - s₁.1)) % n = 0 := h0
        have hs1 := s₁.2; have hs2 := s₂.2
        have hEq : s₁.1 = s₂.1 := by
          by_cases hle : s₁.1 ≤ s₂.1
          · have h1 : s₂.1 + (n - s₁.1) = (s₂.1 - s₁.1) + n := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod0
            omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hmod0
            omega
        exact hne (Fin.ext hEq)
      have hfix : (baseSet i₁).image (rotFin hn t) = baseSet i₁ := by
        have h := congrArg (fun S => S.image (rotFin hn ⟨(n - s₁.1) % n, Nat.mod_lt _ hn⟩)) heq.symm
        dsimp only [φ] at h
        rw [hshift, hshift] at h
        have hzero1 : (⟨(s₁.1 + (n - s₁.1) % n) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨0, hn⟩ := by
          ext; simp only [Nat.add_mod_mod]
          have : s₁.1 + (n - s₁.1) = n := by omega
          rw [this, Nat.mod_self]
        have ht_eq : (⟨(s₂.1 + (n - s₁.1) % n) % n, Nat.mod_lt _ hn⟩ : Fin n) = t := by
          ext; simp [t, Nat.add_mod_mod]
        rw [hzero1, ht_eq] at h
        have hid : (baseSet i₁).image (rotFin hn ⟨0, hn⟩) = baseSet i₁ := by
          ext x; simp [rotFin, Nat.mod_eq_of_lt]
        rw [hid] at h
        exact h
      exact rot_ne_self_of_coprime hn hcop (baseSet i₁) (hbase_card i₁) t ht_ne0 hfix
    subst hsame_s; rfl
  -- Pigeonhole: image of φ equals powersetCard (n / 2) Finset.univ!
  let target : Finset (Finset (Fin n)) := Finset.powersetCard (n / 2) Finset.univ
  have hsub : Finset.univ.image φ ⊆ target := by
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨p, _, rfl⟩
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hφ_card p⟩
  have hcard_eq : (Finset.univ.image φ).card = target.card := by
    rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, hlen,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have himg_eq : Finset.univ.image φ = target :=
    Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
  -- Every S with S.card = n/2 is in target = image φ, so it inherits injectivity from its canonical cert!
  intro S hScard
  have hSmem : S ∈ Finset.univ.image φ := by
    rw [himg_eq]
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩
  rcases Finset.mem_image.mp hSmem with ⟨⟨idx, s⟩, _, rfl⟩
  exact inj_rot hn row0 (baseSet idx) s (cert_implies_inj row0 certs[idx.1] (hcert_at idx)).2

end PresencisGF8AME

