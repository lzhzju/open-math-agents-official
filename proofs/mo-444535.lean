import OMAStatements.S_mo_444535
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Algebra.Order.Module.PositiveLinearMap
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Recovering a convex potential from a quadratic transport plan

Credit: @lzhzju. Original question by Yly: https://mathoverflow.net/questions/444535

## Proof

Write Q = [0,1]², k(x,y) = ⟨y,x⟩ and L = max {‖y‖ : y ∈ Q}. Let K be the
set of L-Lipschitz real functions b on Q with b(0) = 0. This is a nonempty
closed equicontinuous family, uniformly bounded by L². Arzelà–Ascoli makes
K compact in the uniform norm. For b ∈ K and x ∈ ℝ² set

  U_b(x) = max {k(x,y) - b(y) : y ∈ Q},     P_b(x) = U_b(x) - U_b(0).

The maximum is attained. As a supremum of affine functions with slopes in
Q, U_b is convex and L-Lipschitz. Every maximizing y supports P_b at x.
Conversely, for each y ∈ Q, a minimizer of P_b(z) - k(z,y) over z ∈ Q
provides a point supported by y. Hence P_b satisfies both boundary clauses.

For an observed probability plan σ minimize over b ∈ K the integral F_σ(b)
of G_b(x,y) = U_b(x) + b(y) - k(x,y). This integrand is nonnegative and
continuous. The maximum formula gives ‖U_b - U_d‖∞ ≤ ‖b - d‖∞ and hence
‖G_b - G_d‖∞ ≤ 2‖b - d‖∞. A minimizer b_σ therefore exists. Choose one
for each σ and take the recovery rule to be P_{b_σ}.

Suppose π is optimal and has marginals μ and ν. The identity
‖x-y‖² = ‖x‖² + ‖y‖² - 2k(x,y) shows that π maximizes the integral of k.
Compact Kantorovich duality identifies its value with the infimum of
∫A dμ + ∫B dν over continuous A,B with A(x) + B(y) ≥ k(x,y). For any such
pair take d(y) = max_x (k(x,y) - A(x)). Then d ≤ B, d is L-Lipschitz, and
U_d ≤ A. Subtracting d(0) gives b ∈ K and preserves U_b(x) + b(y).
Thus 0 ≤ F_π(b_π) ≤ ∫A dμ + ∫B dν - ∫k dπ. Taking the infimum gives
F_π(b_π) = 0. For any b with F_π(b) = 0, the nonnegative integrand vanishes
π-almost everywhere. At such a pair (x,y), y attains the maximum defining
U_b(x), so y supports P_b at x. This proves exact compatibility.

Finally, let σ_n converge weakly to π and put b_n = b_{σ_n}. Minimality
and weak convergence give 0 ≤ F_{σ_n}(b_n) ≤ F_{σ_n}(b_π) → 0. Any
subsequence of the b_n has a further subsequence converging uniformly to
some b in K. Along it, |F_{σ_n}(b_n) - F_π(b)| is bounded by
2‖b_n - b‖∞ + |F_{σ_n}(b) - F_π(b)|, which tends to zero. Thus P_b is
compatible with π, and ‖P_{b_n} - P_b‖∞ ≤ 2‖b_n - b‖∞ tends to zero.
If the claimed approximation failed for some ε > 0, there would be a
subsequence staying at least ε from every compatible normalized potential.
The further subsequence just constructed contradicts this. The argument
allows several compatible potentials when a density vanishes.

The compact duality theorem below is adapted from the cited ATLAS source.
-/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

Compact Kantorovich duality from Deicyde/atlas-lean, Apache-2.0.
https://github.com/Deicyde/atlas-lean/blob/035e1808ca0c8983682b74153a02628d616d77ce/MathlibExt/MeasureTheory/OptimalTransport/Kantorovich.lean
Adapted the two probability-measure map calls and module header for the pinned Mathlib.
-/





section
open MeasureTheory
open scoped BoundedContinuousFunction CompactlySupported ENNReal

namespace MathlibExt.MeasureTheory.OptimalTransport.KantorovichWanted

/-!
# Kantorovich duality on compact metric spaces

Strong Kantorovich duality on products of nonempty compact
metric Borel probability spaces with continuous cost.
-/

/-- Coupling of `μ` and `ν`: prob. measure on `X × Y` with marginals `μ`, `ν`. -/
def IsCoupling {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (π : ProbabilityMeasure (X × Y)) : Prop :=
  (μ : Measure X) = (π : Measure (X × Y)).map Prod.fst ∧
    (ν : Measure Y) = (π : Measure (X × Y)).map Prod.snd

/-- Values of `∫ c dπ` over couplings `π` of `μ`, `ν`. -/
def primalValues {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (c : X × Y → ℝ) : Set ℝ :=
  {r : ℝ | ∃ π : ProbabilityMeasure (X × Y),
    IsCoupling μ ν π ∧ r = ∫ p, c p ∂(π : Measure (X × Y))}

/-- Dual feasibility: continuous `φ`, `ψ` with `φ x + ψ y ≤ c (x,y)`. -/
def DualFeasible {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (c : X × Y → ℝ) (φ : X → ℝ) (ψ : Y → ℝ) : Prop :=
  Continuous φ ∧ Continuous ψ ∧ ∀ x y, φ x + ψ y ≤ c (x, y)

/-- A continuous real function on a compact space is integrable w.r.t. any finite measure. -/
private lemma integrable_continuous_compact
    {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    (f : X → ℝ) (hf : Continuous f) (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable f μ := by
  rw [← integrableOn_univ]
  exact ContinuousOn.integrableOn_compact isCompact_univ hf.continuousOn

/-- The product of `μ` and `ν` is a coupling of `μ` and `ν`. -/
private lemma isCoupling_prod
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) :
    IsCoupling μ ν (μ.prod ν) := by
  refine ⟨?_, ?_⟩
  · have h : ((μ.prod ν).map measurable_fst.aemeasurable : ProbabilityMeasure X) = μ :=
      ProbabilityMeasure.map_fst_prod μ ν
    have h2 := congrArg (fun π : ProbabilityMeasure X => (π : Measure X)) h
    rw [ProbabilityMeasure.toMeasure_map] at h2
    exact h2.symm
  · have h : ((μ.prod ν).map measurable_snd.aemeasurable : ProbabilityMeasure Y) = ν :=
      ProbabilityMeasure.map_snd_prod μ ν
    have h2 := congrArg (fun π : ProbabilityMeasure Y => (π : Measure Y)) h
    rw [ProbabilityMeasure.toMeasure_map] at h2
    exact h2.symm

/-- Weak duality: any dual-feasible value is below any primal (coupling) value. -/
private lemma dual_le_primal_of_isCoupling
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CompactSpace X] [CompactSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (c : X × Y → ℝ) (hc : Continuous c) (φ : X → ℝ) (ψ : Y → ℝ)
    (hφ : Continuous φ) (hψ : Continuous ψ)
    (hle : ∀ x y, φ x + ψ y ≤ c (x, y))
    (π : ProbabilityMeasure (X × Y)) (hπ : IsCoupling μ ν π) :
    (∫ x, φ x ∂(μ : Measure X)) + ∫ y, ψ y ∂(ν : Measure Y)
      ≤ ∫ p, c p ∂(π : Measure (X × Y)) := by
  obtain ⟨hμ, hν⟩ := hπ
  have hφπ : Integrable (fun p : X × Y => φ p.1) (π : Measure (X × Y)) :=
    integrable_continuous_compact _ (hφ.comp continuous_fst) _
  have hψπ : Integrable (fun p : X × Y => ψ p.2) (π : Measure (X × Y)) :=
    integrable_continuous_compact _ (hψ.comp continuous_snd) _
  have hcπ : Integrable c (π : Measure (X × Y)) :=
    integrable_continuous_compact _ hc _
  have eφ : (∫ x, φ x ∂(μ : Measure X))
      = ∫ p : X × Y, φ p.1 ∂(π : Measure (X × Y)) := by
    rw [hμ, integral_map measurable_fst.aemeasurable hφ.aestronglyMeasurable]
  have eψ : (∫ y, ψ y ∂(ν : Measure Y))
      = ∫ p : X × Y, ψ p.2 ∂(π : Measure (X × Y)) := by
    rw [hν, integral_map measurable_snd.aemeasurable hψ.aestronglyMeasurable]
  rw [eφ, eψ, ← integral_add hφπ hψπ]
  exact integral_mono_ae (hφπ.add hψπ) hcπ
    (Filter.Eventually.of_forall fun p => hle p.1 p.2)

/-- The primal problem is feasible: the product coupling always exists. -/
private lemma primalValues_nonempty
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (c : X × Y → ℝ) :
    (primalValues μ ν c).Nonempty :=
  ⟨∫ p, c p ∂((μ.prod ν) : Measure (X × Y)),
    μ.prod ν, isCoupling_prod μ ν, rfl⟩

/-- The dual problem is feasible: halved-minimum constants always work. -/
private lemma dualValues_nonempty
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CompactSpace X] [CompactSpace Y] [Nonempty X] [Nonempty Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (c : X × Y → ℝ) (hc : Continuous c) :
    {r : ℝ | ∃ φ : X → ℝ, ∃ ψ : Y → ℝ,
      DualFeasible c φ ψ ∧
      r = (∫ x, φ x ∂(μ : Measure X)) + ∫ y, ψ y ∂(ν : Measure Y)}.Nonempty := by
  obtain ⟨p₀, -, hp₀⟩ :=
    isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
  have hmin : ∀ x : X, ∀ y : Y, c p₀ ≤ c (x, y) :=
    fun x y => isMinOn_iff.mp hp₀ (x, y) (Set.mem_univ _)
  refine ⟨c p₀, (fun _ => c p₀ / 2), (fun _ => c p₀ / 2),
    ⟨continuous_const, continuous_const, fun x y => ?_⟩, ?_⟩
  · have h := hmin x y
    change c p₀ / 2 + c p₀ / 2 ≤ c (x, y)
    linarith
  · have h1 : (∫ _ : X, c p₀ / 2 ∂(μ : Measure X)) = c p₀ / 2 := by simp
    have h2 : (∫ _ : Y, c p₀ / 2 ∂(ν : Measure Y)) = c p₀ / 2 := by simp
    rw [h1, h2]
    ring

/-- A continuous real function on a nonempty compact space as a bounded continuous function. -/
private noncomputable def mkBCF
    {W : Type*} [TopologicalSpace W] [CompactSpace W] [Nonempty W]
    (f : W → ℝ) (hf : Continuous f) : W →ᵇ ℝ where
  toContinuousMap := ⟨f, hf⟩
  map_bounded' := by
    obtain ⟨z₁, -, hz₁⟩ :=
      isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.continuousOn
    obtain ⟨z₀, -, hz₀⟩ :=
      isCompact_univ.exists_isMinOn Set.univ_nonempty hf.continuousOn
    refine ⟨|f z₁| + |f z₀|, fun x y => ?_⟩
    rw [dist_eq_norm, Real.norm_eq_abs]
    have hx1 : f x ≤ f z₁ := isMaxOn_iff.mp hz₁ x (Set.mem_univ _)
    have hx0 : f z₀ ≤ f x := isMinOn_iff.mp hz₀ x (Set.mem_univ _)
    have hy1 : f y ≤ f z₁ := isMaxOn_iff.mp hz₁ y (Set.mem_univ _)
    have hy0 : f z₀ ≤ f y := isMinOn_iff.mp hz₀ y (Set.mem_univ _)
    have g1 : f z₁ ≤ |f z₁| := le_abs_self _
    have g2 : -(f z₀) ≤ |f z₀| := neg_le_abs _
    rw [abs_le]
    constructor <;> linarith

private theorem mkBCF_apply
    {W : Type*} [TopologicalSpace W] [CompactSpace W] [Nonempty W]
    (f : W → ℝ) (hf : Continuous f) (x : W) : mkBCF f hf x = f x := rfl

/-- A bounded continuous function on a nonempty compact space attains its maximum. -/
private theorem exists_max_attain
    {W : Type*} [TopologicalSpace W] [CompactSpace W] [Nonempty W]
    (f : W →ᵇ ℝ) : ∃ z₀, ∀ z, f z ≤ f z₀ := by
  obtain ⟨z₀, -, hz₀⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty f.continuous.continuousOn
  exact ⟨z₀, fun z => isMaxOn_iff.mp hz₀ z (Set.mem_univ _)⟩

/-- ENNReal subtraction reverses strict inequality on compacta: helper for outer regularity. -/
private theorem ennreal_sub_lt_of_lt {a b r : ℝ≥0∞}
    (ha : a ≠ ∞) (hb : b ≠ ∞) (hr : r ≠ ∞) (hbr : b < r) (hra : r ≤ a) :
    a - r < a - b := by
  have hba : b ≤ a := hbr.le.trans hra
  have h1 : (a - r).toReal < (a - b).toReal := by
    rw [ENNReal.toReal_sub_of_le hra ha, ENNReal.toReal_sub_of_le hba ha]
    have hbr' : b.toReal < r.toReal := (ENNReal.toReal_lt_toReal hb hr).mpr hbr
    linarith
  have h2 : a - r ≠ ∞ := ne_top_of_le_ne_top ha tsub_le_self
  have h3 : a - b ≠ ∞ := ne_top_of_le_ne_top ha tsub_le_self
  exact (ENNReal.toReal_lt_toReal h2 h3).mp h1

/-- A finite Borel measure on a compact metric space is regular. -/
private instance regular_of_finite_compact_metric
    {W : Type*} [MetricSpace W] [CompactSpace W]
    [MeasurableSpace W] [BorelSpace W]
    {μ : Measure W} [IsFiniteMeasure μ] : μ.Regular := by
  have hfin : IsFiniteMeasureOnCompacts μ := ⟨by
    intro K hK
    exact lt_of_le_of_lt (measure_mono (Set.subset_univ _)) (measure_lt_top μ _)⟩
  have hinner_open : μ.InnerRegularWRT IsCompact IsOpen :=
    innerRegularWRT_isCompact_isOpen μ
  have hinner_meas : μ.InnerRegularWRT (fun s ↦ IsCompact s ∧ IsClosed s) MeasurableSet :=
    innerRegular_isCompact_isClosed_measurableSet_of_finite μ
  have houter : μ.OuterRegular := ⟨fun {A} hA r hr => by
    by_cases hrU : r ≤ μ Set.univ
    · have hAfin : μ A ≠ ∞ := measure_ne_top μ A
      have hUfin : μ Set.univ ≠ ∞ := measure_ne_top μ Set.univ
      have hrfin : r ≠ ∞ := ne_top_of_le_ne_top hUfin hrU
      have hcompl : μ Aᶜ = μ Set.univ - μ A := measure_compl hA hAfin
      have hr'lt : μ Set.univ - r < μ Aᶜ := by
        rw [hcompl]
        exact ennreal_sub_lt_of_lt hUfin hAfin hrfin hr hrU
      obtain ⟨K, hKA, ⟨hKcomp, hKclosed⟩, hr'K⟩ :=
        hinner_meas hA.compl (μ Set.univ - r) hr'lt
      have hKfin : μ K ≠ ∞ := measure_ne_top μ K
      have hKmeas : MeasurableSet K := hKclosed.measurableSet
      have hKU : μ K ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      refine ⟨Kᶜ, fun x hx => ?_, hKclosed.isOpen_compl, ?_⟩
      · simp only [Set.mem_compl_iff]
        exact fun hKx => hKA hKx hx
      · rw [measure_compl hKmeas hKfin]
        have h1 : (μ Set.univ - μ K).toReal < r.toReal := by
          rw [ENNReal.toReal_sub_of_le hKU hUfin]
          have hr'K' : (μ Set.univ - r).toReal < (μ K).toReal := by
            have hsub : μ Set.univ - r ≠ ∞ :=
              ne_top_of_le_ne_top hUfin tsub_le_self
            exact (ENNReal.toReal_lt_toReal hsub hKfin).mpr hr'K
          rw [ENNReal.toReal_sub_of_le hrU hUfin] at hr'K'
          linarith
        have h2 : μ Set.univ - μ K ≠ ∞ := ne_top_of_le_ne_top hUfin tsub_le_self
        exact (ENNReal.toReal_lt_toReal h2 hrfin).mp h1
    · exact ⟨Set.univ, Set.subset_univ _, isOpen_univ, lt_of_not_ge hrU⟩⟩
  exact Measure.Regular.mk (toIsFiniteMeasureOnCompacts := hfin)
    (toOuterRegular := houter) hinner_open

/-- Sum of a pair of bounded continuous functions as a function on the product. -/
private noncomputable def phiPlusPsi
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [Nonempty X] [Nonempty Y]
    (d : (X →ᵇ ℝ) × (Y →ᵇ ℝ)) : (X × Y) →ᵇ ℝ :=
  mkBCF (fun z => d.1 z.1 + d.2 z.2)
    ((d.1.continuous.comp continuous_fst).add (d.2.continuous.comp continuous_snd))

private theorem phiPlusPsi_apply
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [Nonempty X] [Nonempty Y]
    (d : (X →ᵇ ℝ) × (Y →ᵇ ℝ)) (z : X × Y) :
    phiPlusPsi d z = d.1 z.1 + d.2 z.2 := rfl

/-- The sum map as a linear map into bounded continuous functions on the product. -/
private noncomputable def PhiLM
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [Nonempty X] [Nonempty Y] :
    ((X →ᵇ ℝ) × (Y →ᵇ ℝ)) →ₗ[ℝ] ((X × Y) →ᵇ ℝ) where
  toFun := phiPlusPsi
  map_add' d e := by
    apply BoundedContinuousFunction.ext
    intro z
    have h1 : (d + e).1 z.1 = d.1 z.1 + e.1 z.1 := rfl
    have h2 : (d + e).2 z.2 = d.2 z.2 + e.2 z.2 := rfl
    simp only [phiPlusPsi_apply, BoundedContinuousFunction.add_apply, h1, h2]
    ring
  map_smul' c d := by
    apply BoundedContinuousFunction.ext
    intro z
    have h1 : (c • d).1 z.1 = c • d.1 z.1 := rfl
    have h2 : (c • d).2 z.2 = c • d.2 z.2 := rfl
    simp only [phiPlusPsi_apply, BoundedContinuousFunction.smul_apply, h1, h2, smul_add,
      RingHom.id_apply]

/-- The dual objective as a linear map on pairs of bounded continuous functions. -/
private noncomputable def dualValLM
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] [CompactSpace X] [CompactSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    [OpensMeasurableSpace X] [OpensMeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ((X →ᵇ ℝ) × (Y →ᵇ ℝ)) →ₗ[ℝ] ℝ where
  toFun d := (∫ x, d.1 x ∂μ) + ∫ y, d.2 y ∂ν
  map_add' d e := by
    have hφ1 : Integrable (fun x => d.1 x) μ :=
      integrable_continuous_compact _ d.1.continuous _
    have hφ2 : Integrable (fun x => e.1 x) μ :=
      integrable_continuous_compact _ e.1.continuous _
    have hψ1 : Integrable (fun y => d.2 y) ν :=
      integrable_continuous_compact _ d.2.continuous _
    have hψ2 : Integrable (fun y => e.2 y) ν :=
      integrable_continuous_compact _ e.2.continuous _
    have e1 : (fun x => (d + e).1 x) = (fun x => d.1 x + e.1 x) := rfl
    have e2 : (fun y => (d + e).2 y) = (fun y => d.2 y + e.2 y) := rfl
    change (∫ x, (d + e).1 x ∂μ) + ∫ y, (d + e).2 y ∂ν = _
    rw [e1, e2, integral_add hφ1 hφ2, integral_add hψ1 hψ2]
    ring
  map_smul' c d := by
    have e1 : (fun x => (c • d).1 x) = (fun x => c • d.1 x) := rfl
    have e2 : (fun y => (c • d).2 y) = (fun y => c • d.2 y) := rfl
    change (∫ x, (c • d).1 x ∂μ) + ∫ y, (c • d).2 y ∂ν = _
    simp only [e1, e2, integral_smul, smul_add, RingHom.id_apply]

private theorem PhiLM_apply
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [Nonempty X] [Nonempty Y]
    (d : (X →ᵇ ℝ) × (Y →ᵇ ℝ)) (z : X × Y) :
    (PhiLM d) z = d.1 z.1 + d.2 z.2 := rfl

/-- Dual values are bounded above (by any primal value). -/
private theorem dual_bddAbove
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CompactSpace X] [CompactSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (c : X × Y → ℝ) (hc : Continuous c) :
    BddAbove {r : ℝ | ∃ φ : X → ℝ, ∃ ψ : Y → ℝ,
      DualFeasible c φ ψ ∧
      r = (∫ x, φ x ∂(μ : Measure X)) + ∫ y, ψ y ∂(ν : Measure Y)} := by
  refine ⟨∫ p, c p ∂((μ.prod ν) : Measure (X × Y)), ?_⟩
  rintro r ⟨φ, ψ, hfeas, rfl⟩
  obtain ⟨hφ, hψ, hle⟩ := hfeas
  exact dual_le_primal_of_isCoupling μ ν c hc φ ψ hφ hψ hle _ (isCoupling_prod μ ν)

/-- Primal values are bounded below (by the minimum of `c`). -/
private theorem primal_bddBelow
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CompactSpace X] [CompactSpace Y] [Nonempty X] [Nonempty Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (c : X × Y → ℝ) (hc : Continuous c) :
    BddBelow (primalValues μ ν c) := by
  obtain ⟨p₀, -, hp₀⟩ :=
    isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
  refine ⟨c p₀, ?_⟩
  rintro q ⟨π, hπ, rfl⟩
  have hmin : ∀ z, c p₀ ≤ c z := fun z => isMinOn_iff.mp hp₀ z (Set.mem_univ _)
  have h1 : Integrable c (π : Measure (X × Y)) :=
    integrable_continuous_compact _ hc _
  have h2 : Integrable (fun _ : X × Y => c p₀) (π : Measure (X × Y)) :=
    integrable_const _
  have hle := integral_mono_ae h2 h1 (Filter.Eventually.of_forall hmin)
  simpa using hle

/-- Key estimate: shifting a pair down by an upper bound on the violation stays
below the dual supremum. -/
private theorem key_le
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CompactSpace X] [CompactSpace Y] [Nonempty X] [Nonempty Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (c : X × Y → ℝ) (hc : Continuous c)
    (d : (X →ᵇ ℝ) × (Y →ᵇ ℝ)) (m : ℝ) (hm : ∀ z, (PhiLM d) z - c z ≤ m) :
    (dualValLM (μ : Measure X) (ν : Measure Y) d) - m ≤ sSup {r : ℝ | ∃ φ : X → ℝ,
      ∃ ψ : Y → ℝ, DualFeasible c φ ψ ∧
      r = (∫ x, φ x ∂(μ : Measure X)) + ∫ y, ψ y ∂(ν : Measure Y)} := by
  have hbdd := dual_bddAbove μ ν c hc
  have hmem : (dualValLM (μ : Measure X) (ν : Measure Y) d) - m ∈ {r : ℝ | ∃ φ : X → ℝ,
      ∃ ψ : Y → ℝ, DualFeasible c φ ψ ∧
      r = (∫ x, φ x ∂(μ : Measure X)) + ∫ y, ψ y ∂(ν : Measure Y)} := by
    refine ⟨⇑(d.1 - BoundedContinuousFunction.const X m), ⇑d.2,
      ⟨(d.1 - BoundedContinuousFunction.const X m).continuous, d.2.continuous, ?_⟩, ?_⟩
    · intro x y
      have h := hm (x, y)
      rw [PhiLM_apply] at h
      have hc1 : (d.1 - BoundedContinuousFunction.const X m) x = d.1 x - m := rfl
      rw [hc1]
      linarith
    · have hint1 : Integrable (fun x => d.1 x) (μ : Measure X) :=
        integrable_continuous_compact _ d.1.continuous _
      have hcm : Integrable (fun _ : X => m) (μ : Measure X) := integrable_const _
      have eφ : (∫ x, (d.1 - BoundedContinuousFunction.const X m) x ∂(μ : Measure X))
          = (∫ x, d.1 x ∂(μ : Measure X)) - m := by
        have e : (fun x => (d.1 - BoundedContinuousFunction.const X m) x)
            = (fun x => d.1 x - m) := rfl
        rw [e, integral_sub hint1 hcm]
        congr 1
        simp
      have hval : (dualValLM (μ : Measure X) (ν : Measure Y) d)
          = (∫ x, d.1 x ∂(μ : Measure X)) + ∫ y, d.2 y ∂(ν : Measure Y) := rfl
      rw [hval, eφ]
      ring
  exact le_csSup hbdd hmem

/-- Strictly negative bounded continuous functions form an open set. -/
private theorem isOpen_negBCF
    {W : Type*} [TopologicalSpace W] [CompactSpace W] [Nonempty W] :
    IsOpen {w : W →ᵇ ℝ | ∀ z, w z < 0} := by
  rw [Metric.isOpen_iff]
  intro w hw
  obtain ⟨z₀, hz₀⟩ := exists_max_attain w
  have hneg : w z₀ < 0 := hw z₀
  refine ⟨-(w z₀), by linarith, fun w' hw' => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hw'
  intro z
  have h3 : w' z - w z ≤ ‖w' - w‖ := by
    have hnorm := (w' - w).norm_coe_le_norm z
    rw [BoundedContinuousFunction.sub_apply, Real.norm_eq_abs] at hnorm
    exact le_trans (le_abs_self _) hnorm
  have h4 : w z ≤ w z₀ := hz₀ z
  linarith

/-- Strictly negative bounded continuous functions form a convex set. -/
private theorem convex_negBCF
    {W : Type*} [TopologicalSpace W] :
    Convex ℝ {w : W →ᵇ ℝ | ∀ z, w z < 0} := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab z
  have e : (a • w₁ + b • w₂) z = a * w₁ z + b * w₂ z := by
    rw [BoundedContinuousFunction.add_apply, BoundedContinuousFunction.smul_apply,
      BoundedContinuousFunction.smul_apply, smul_eq_mul, smul_eq_mul]
  rw [e]
  have h1 : a * w₁ z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha (le_of_lt (hw₁ z))
  have h2 : b * w₂ z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb (le_of_lt (hw₂ z))
  by_cases ha0 : a = 0
  · have hb1 : b = 1 := by linarith
    rw [ha0, hb1]
    simp only [zero_mul, one_mul, zero_add]
    exact hw₂ z
  · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hlt : a * w₁ z < 0 := mul_neg_of_pos_of_neg hapos (hw₁ z)
    linarith

/-- The affine map whose sublevel set (at `0`) is the separating set. -/
private noncomputable def sepMap
    {W : Type*} [TopologicalSpace W] (cb : W →ᵇ ℝ) (t : ℝ) :
    ((W →ᵇ ℝ) × ℝ) → (W →ᵇ ℝ) := fun p => p.1 - cb - (p.2 - t) • 1

private theorem sepMap_apply
    {W : Type*} [TopologicalSpace W] (cb : W →ᵇ ℝ) (t : ℝ)
    (p : (W →ᵇ ℝ) × ℝ) (z : W) :
    sepMap cb t p z = p.1 z - cb z - (p.2 - t) := by
  change (p.1 - cb - (p.2 - t) • 1) z = _
  rw [BoundedContinuousFunction.sub_apply, BoundedContinuousFunction.sub_apply,
    BoundedContinuousFunction.smul_apply]
  congr 1
  have h1 : (1 : (W →ᵇ ℝ)) z = 1 := rfl
  rw [h1, smul_eq_mul, mul_one]

private theorem sepMap_continuous
    {W : Type*} [TopologicalSpace W] (cb : W →ᵇ ℝ) (t : ℝ) :
    Continuous (sepMap cb t) := by
  have h1 : Continuous (fun p : (W →ᵇ ℝ) × ℝ => p.1 - cb) :=
    continuous_fst.sub continuous_const
  have h2 : Continuous (fun p : (W →ᵇ ℝ) × ℝ => (p.2 - t) • (1 : (W →ᵇ ℝ))) :=
    (continuous_snd.sub continuous_const).smul continuous_const
  have h3 := h1.sub h2
  exact h3

/-- The separating open convex set: pairs strictly below the cost-shifted threshold. -/
private noncomputable def sepSet
    {W : Type*} [TopologicalSpace W] (cb : W →ᵇ ℝ) (t : ℝ) :
    Set ((W →ᵇ ℝ) × ℝ) := sepMap cb t ⁻¹' {w | ∀ z, w z < 0}

private theorem sepSet_mem
    {W : Type*} [TopologicalSpace W] (cb : W →ᵇ ℝ) (t : ℝ)
    (p : (W →ᵇ ℝ) × ℝ) :
    p ∈ sepSet cb t ↔ ∀ z, p.1 z - cb z - (p.2 - t) < 0 := by
  constructor
  · intro h z
    have h2 := h z
    rwa [sepMap_apply] at h2
  · intro h z
    show (sepMap cb t p) z < 0
    rw [sepMap_apply]
    exact h z

private theorem isOpen_sepSet
    {W : Type*} [TopologicalSpace W] [CompactSpace W] [Nonempty W]
    (cb : W →ᵇ ℝ) (t : ℝ) : IsOpen (sepSet cb t) :=
  isOpen_negBCF.preimage (sepMap_continuous cb t)

private theorem sepMap_affine
    {W : Type*} [TopologicalSpace W] (cb : W →ᵇ ℝ) (t : ℝ)
    (p q : (W →ᵇ ℝ) × ℝ) (a b : ℝ) (hab : a + b = 1) :
    sepMap cb t (a • p + b • q) = a • sepMap cb t p + b • sepMap cb t q := by
  apply BoundedContinuousFunction.ext
  intro z
  have e1 : ((a • p + b • q).1) z = a • p.1 z + b • q.1 z := rfl
  have e2 : (a • p + b • q).2 = a • p.2 + b • q.2 := rfl
  rw [sepMap_apply, e1, e2, BoundedContinuousFunction.add_apply,
    BoundedContinuousFunction.smul_apply, BoundedContinuousFunction.smul_apply,
    sepMap_apply, sepMap_apply]
  simp only [smul_eq_mul]
  linear_combination (cb z - t) * hab

private theorem convex_sepSet
    {W : Type*} [TopologicalSpace W] (cb : W →ᵇ ℝ) (t : ℝ) :
    Convex ℝ (sepSet cb t) := by
  intro p hp q hq a b ha hb hab
  have hp' : sepMap cb t p ∈ {w : W →ᵇ ℝ | ∀ z, w z < 0} := hp
  have hq' : sepMap cb t q ∈ {w : W →ᵇ ℝ | ∀ z, w z < 0} := hq
  have haff := sepMap_affine cb t p q a b hab
  change sepMap cb t (a • p + b • q) ∈ {w : W →ᵇ ℝ | ∀ z, w z < 0}
  rw [haff]
  exact convex_negBCF hp' hq' ha hb hab

private theorem nonempty_sepSet
    {W : Type*} [TopologicalSpace W] (cb : W →ᵇ ℝ) (t : ℝ) :
    (sepSet cb t).Nonempty := by
  refine ⟨(cb - 1, t + 1), ?_⟩
  rw [sepSet_mem]
  intro z
  have e : (cb - 1) z = cb z - 1 := rfl
  rw [e]
  linarith

/-- The graph of the dual objective over the sum map, as a submodule. -/
private noncomputable def graphSub
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] [CompactSpace X] [CompactSpace Y]
    [Nonempty X] [Nonempty Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    [OpensMeasurableSpace X] [OpensMeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Submodule ℝ (((X × Y) →ᵇ ℝ) × ℝ) :=
  LinearMap.range (LinearMap.prod PhiLM (dualValLM μ ν))

/-- The graph is disjoint from the separating set. -/
private theorem disjoint_graph_sepSet
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CompactSpace X] [CompactSpace Y] [Nonempty X] [Nonempty Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (c : X × Y → ℝ) (hc : Continuous c)
    (Dstar ε : ℝ) (hε : 0 < ε)
    (hD : ∀ (d : (X →ᵇ ℝ) × (Y →ᵇ ℝ)) (m : ℝ),
      (∀ z, (PhiLM d) z - c z ≤ m) →
      (dualValLM (μ : Measure X) (ν : Measure Y) d) - m ≤ Dstar) :
    Disjoint (sepSet (mkBCF c hc) (Dstar + ε))
      (↑(graphSub (μ : Measure X) (ν : Measure Y))) := by
  have eprod : ∀ dd, (LinearMap.prod PhiLM (dualValLM (μ : Measure X) (ν : Measure Y))) dd
      = (PhiLM dd, dualValLM (μ : Measure X) (ν : Measure Y) dd) := fun dd => rfl
  rw [Set.disjoint_left]
  rintro p hpU hpmem
  obtain ⟨d, rfl⟩ := hpmem
  rw [eprod] at hpU
  rw [sepSet_mem] at hpU
  have hpU' : ∀ z, (PhiLM d) z - (mkBCF c hc) z
      - ((dualValLM (μ : Measure X) (ν : Measure Y) d) - (Dstar + ε)) < 0 := hpU
  obtain ⟨z₀, hz₀⟩ := exists_max_attain (PhiLM d - mkBCF c hc)
  have hmax : ∀ z, (PhiLM d) z - c z ≤ (PhiLM d) z₀ - c z₀ := by
    intro z
    have h := hz₀ z
    have e : ∀ w : X × Y, (PhiLM d - mkBCF c hc) w = (PhiLM d) w - c w :=
      fun w => rfl
    rwa [e z, e z₀] at h
  have hkey := hD d ((PhiLM d) z₀ - c z₀) hmax
  have hlt := hpU' z₀
  have e0 : (mkBCF c hc) z₀ = c z₀ := rfl
  rw [e0] at hlt
  linarith

/-- Separation produces a positive linear functional dominating the dual objective. -/
private theorem exists_posFunctional
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CompactSpace X] [CompactSpace Y] [Nonempty X] [Nonempty Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (c : X × Y → ℝ) (hc : Continuous c)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Pim : ((X × Y) →ᵇ ℝ) →ₗ[ℝ] ℝ,
      (∀ w, (∀ z, 0 ≤ w z) → 0 ≤ Pim w) ∧
      (∀ d, Pim (PhiLM d) = dualValLM (μ : Measure X) (ν : Measure Y) d) ∧
      Pim (mkBCF c hc) ≤ sSup {r : ℝ | ∃ φ : X → ℝ, ∃ ψ : Y → ℝ,
        DualFeasible c φ ψ ∧
        r = (∫ x, φ x ∂(μ : Measure X)) + ∫ y, ψ y ∂(ν : Measure Y)} + ε ∧
      Pim 1 = 1 := by
  set Dstar : ℝ := sSup {r : ℝ | ∃ φ : X → ℝ, ∃ ψ : Y → ℝ,
      DualFeasible c φ ψ ∧
      r = (∫ x, φ x ∂(μ : Measure X)) + ∫ y, ψ y ∂(ν : Measure Y)}
  have hD : ∀ (d : (X →ᵇ ℝ) × (Y →ᵇ ℝ)) (m : ℝ),
      (∀ z, (PhiLM d) z - c z ≤ m) →
      (dualValLM (μ : Measure X) (ν : Measure Y) d) - m ≤ Dstar :=
    fun d m hm => key_le μ ν c hc d m hm
  have hdisj := disjoint_graph_sepSet μ ν c hc Dstar ε hε hD
  have hUopen : IsOpen (sepSet (mkBCF c hc) (Dstar + ε)) := isOpen_sepSet _ _
  have hUconv : Convex ℝ (sepSet (mkBCF c hc) (Dstar + ε)) := convex_sepSet _ _
  have hMconv := Submodule.convex (graphSub (μ : Measure X) (ν : Measure Y))
  obtain ⟨F, γ, hUs, hMt⟩ := geometric_hahn_banach_open hUconv hUopen hMconv hdisj
  have hF0 : ∀ m : ((X × Y) →ᵇ ℝ) × ℝ,
      m ∈ (graphSub (μ : Measure X) (ν : Measure Y)) → F m = 0 := by
    intro m hm
    by_contra hne
    have hmem : ((γ - 1) / F m) • m ∈ (graphSub (μ : Measure X) (ν : Measure Y)) :=
      Submodule.smul_mem _ _ hm
    have hle := hMt _ hmem
    have hFm : F (((γ - 1) / F m) • m) = γ - 1 := by
      rw [F.map_smul, smul_eq_mul, div_mul_cancel₀ _ hne]
    linarith
  set Λ : ((X × Y) →ᵇ ℝ) →ₗ[ℝ] ℝ := F.toLinearMap.comp (LinearMap.inl ℝ _ _)
  have hΛeq : ∀ v, Λ v = F (v, 0) := fun v => rfl
  have hdecomp : ∀ p : ((X × Y) →ᵇ ℝ) × ℝ, F p = Λ p.1 + p.2 * F (0, 1) := by
    intro p
    have e : p = (p.1, 0) + p.2 • (0, 1) := by
      rw [Prod.ext_iff]
      constructor
      · change p.1 = p.1 + p.2 • (0 : (X × Y) →ᵇ ℝ)
        rw [smul_zero, add_zero]
      · change p.2 = (0 : ℝ) + p.2 • (1 : ℝ)
        rw [smul_eq_mul, mul_one, zero_add]
    conv_lhs => rw [e]
    rw [map_add, F.map_smul, smul_eq_mul, hΛeq]
  have h0mem : (0 : ((X × Y) →ᵇ ℝ) × ℝ)
      ∈ (graphSub (μ : Measure X) (ν : Measure Y)) := ⟨0, map_zero _⟩
  have hγ0 : γ ≤ 0 := by
    have hle := hMt _ h0mem
    rw [map_zero] at hle
    exact hle
  have hFne : F ≠ 0 := by
    intro hF0'
    obtain ⟨p₀, hp₀⟩ := nonempty_sepSet (mkBCF c hc) (Dstar + ε)
    have h1 := hUs p₀ hp₀
    have h2 := hMt _ h0mem
    rw [hF0'] at h1 h2
    simp at h1 h2
    linarith
  have hmemCB : ∀ t : ℝ, Dstar + ε < t →
      (mkBCF c hc, t) ∈ sepSet (mkBCF c hc) (Dstar + ε) := by
    intro t ht
    rw [sepSet_mem]
    intro z
    linarith
  have hα0 : F (0, 1) ≤ 0 := by
    by_contra hpos
    push Not at hpos
    set T : ℝ := max (Dstar + ε + 1) ((γ - F (mkBCF c hc, 0) + 1) / F (0, 1)) with hT
    have hT1 : Dstar + ε < T := by
      rw [hT]
      exact lt_max_iff.mpr (Or.inl (by linarith))
    have hlt := hUs _ (hmemCB T hT1)
    rw [hdecomp] at hlt
    have hlt' : Λ (mkBCF c hc) + T * F (0, 1) < γ := hlt
    have hT2 : ((γ - F (mkBCF c hc, 0) + 1) / F (0, 1)) ≤ T := by
      rw [hT]
      exact le_max_right _ _
    have hmul : ((γ - F (mkBCF c hc, 0) + 1) / F (0, 1)) * F (0, 1)
        = γ - F (mkBCF c hc, 0) + 1 := div_mul_cancel₀ _ (ne_of_gt hpos)
    have hge : γ - F (mkBCF c hc, 0) + 1 ≤ T * F (0, 1) := by
      rw [← hmul]
      exact mul_le_mul_of_nonneg_right hT2 (le_of_lt hpos)
    have hΛcb : Λ (mkBCF c hc) = F (mkBCF c hc, 0) := hΛeq _
    linarith
  have hpos : ∀ w : (X × Y) →ᵇ ℝ, (∀ z, 0 ≤ w z) → 0 ≤ F (w, 0) := by
    intro w hw
    by_contra hneg
    push Not at hneg
    have hmem : ∀ s : ℝ, 0 ≤ s →
        (mkBCF c hc - s • w, Dstar + ε + 1)
          ∈ sepSet (mkBCF c hc) (Dstar + ε) := by
      intro s hs
      rw [sepSet_mem]
      intro z
      have e1 : (mkBCF c hc - s • w) z = (mkBCF c hc) z - s * w z := by
        rw [BoundedContinuousFunction.sub_apply, BoundedContinuousFunction.smul_apply,
          smul_eq_mul]
      rw [e1]
      have hsw : 0 ≤ s * w z := mul_nonneg hs (hw z)
      have hD' : (Dstar + ε + 1) - (Dstar + ε) = 1 := by ring
      rw [hD']
      linarith
    set K : ℝ := |F (mkBCF c hc, 0) + (Dstar + ε + 1) * F (0, 1) - γ| + 1 with hK
    have hKpos : 0 < K := by
      rw [hK]
      linarith [abs_nonneg (F (mkBCF c hc, 0) + (Dstar + ε + 1) * F (0, 1) - γ)]
    set s : ℝ := K / (-F (w, 0)) with hs
    have hne : -F (w, 0) ≠ 0 := neg_ne_zero.mpr (ne_of_lt hneg)
    have hs0 : 0 ≤ s := by
      rw [hs]
      exact div_nonneg (le_of_lt hKpos) (le_of_lt (neg_pos.mpr hneg))
    have hlt := hUs _ (hmem s hs0)
    rw [hdecomp] at hlt
    have hlt' : Λ (mkBCF c hc - s • w) + (Dstar + ε + 1) * F (0, 1) < γ := hlt
    have hdec : Λ (mkBCF c hc - s • w)
        = Λ (mkBCF c hc) - s * Λ w := by
      simp only [map_sub, map_smulₛₗ, RingHom.id_apply, smul_eq_mul]
    rw [hdec] at hlt'
    have hsk : s * (-F (w, 0)) = K := by rw [hs]; exact div_mul_cancel₀ _ hne
    have hsk2 : -(s * F (w, 0)) = K := by rw [← hsk]; ring
    have hΛw : Λ w = F (w, 0) := hΛeq _
    have hsk3 : Λ (mkBCF c hc) - s * Λ w = Λ (mkBCF c hc) + K := by
      rw [hΛw, ← hsk2]; ring
    rw [hsk3, hK] at hlt'
    have habs := neg_le_abs (F (mkBCF c hc, 0) + (Dstar + ε + 1) * F (0, 1) - γ)
    have hΛcb : Λ (mkBCF c hc) = F (mkBCF c hc, 0) := hΛeq _
    linarith
  have hgraph : ∀ d : (X →ᵇ ℝ) × (Y →ᵇ ℝ),
      Λ (PhiLM d) + (dualValLM (μ : Measure X) (ν : Measure Y) d) * F (0, 1) = 0 := by
    intro d
    have hm : (PhiLM d, dualValLM (μ : Measure X) (ν : Measure Y) d)
        ∈ (graphSub (μ : Measure X) (ν : Measure Y)) := ⟨d, rfl⟩
    have h0 := hF0 _ hm
    rw [hdecomp] at h0
    have h0' : Λ (PhiLM d)
        + (dualValLM (μ : Measure X) (ν : Measure Y) d) * F (0, 1) = 0 := h0
    exact h0'
  have hαne : F (0, 1) ≠ 0 := by
    intro hα0
    have hΛlt : ∀ v : (X × Y) →ᵇ ℝ, F (v, 0) < γ := by
      intro v
      obtain ⟨z₀, hz₀⟩ := exists_max_attain (v - mkBCF c hc)
      have hmem : (v, Dstar + ε + (v - mkBCF c hc) z₀ + 1)
          ∈ sepSet (mkBCF c hc) (Dstar + ε) := by
        rw [sepSet_mem]
        intro z
        have hle : v z - (mkBCF c hc) z ≤ (v - mkBCF c hc) z₀ := by
          have h := hz₀ z
          have e : ∀ w : X × Y, (v - mkBCF c hc) w = v w - (mkBCF c hc) w :=
            fun w => rfl
          rwa [e z] at h
        linarith
      have h := hUs _ hmem
      rw [hdecomp] at h
      have h' : Λ v + (Dstar + ε + (v - mkBCF c hc) z₀ + 1) * F (0, 1) < γ := h
      rw [hα0, mul_zero, add_zero] at h'
      rw [hΛeq] at h'
      exact h'
    have hΛ0 : ∀ v : (X × Y) →ᵇ ℝ, F (v, 0) = 0 := by
      intro v
      by_contra hnev
      have hlt := hΛlt (((γ + 1) / F (v, 0)) • v)
      have hsc : F ((((γ + 1) / F (v, 0)) • v), 0) = γ + 1 := by
        have e1 : F ((((γ + 1) / F (v, 0)) • v), 0)
            = Λ ((((γ + 1) / F (v, 0)) • v)) := (hΛeq _).symm
        rw [e1, map_smulₛₗ, RingHom.id_apply, smul_eq_mul, hΛeq]
        exact div_mul_cancel₀ _ hnev
      linarith
    have hFall : F = 0 := by
      apply ContinuousLinearMap.ext
      intro p
      rw [hdecomp]
      have h1 : Λ p.1 = 0 := by rw [hΛeq]; exact hΛ0 p.1
      rw [h1, hα0, mul_zero, add_zero]
      rfl
    exact hFne hFall
  have hαneg : F (0, 1) < 0 := lt_of_le_of_ne hα0 hαne
  have hsmul : ∀ v : (X × Y) →ᵇ ℝ,
      (((-F (0, 1))⁻¹ • Λ) v) = (-F (0, 1))⁻¹ * Λ v := by
    intro v
    rw [LinearMap.smul_apply, smul_eq_mul]
  have hPimPhi : ∀ d : (X →ᵇ ℝ) × (Y →ᵇ ℝ),
      (((-F (0, 1))⁻¹ • Λ) (PhiLM d))
        = dualValLM (μ : Measure X) (ν : Measure Y) d := by
    intro d
    rw [hsmul]
    have hgr := hgraph d
    have hF0' : Λ (PhiLM d)
        = -((dualValLM (μ : Measure X) (ν : Measure Y) d) * F (0, 1)) := by
      linarith
    rw [hF0']
    have hαne' : -F (0, 1) ≠ 0 := neg_ne_zero.mpr hαne
    have hinv : (-F (0, 1))⁻¹ * (-F (0, 1)) = 1 := inv_mul_cancel₀ hαne'
    linear_combination (dualValLM (μ : Measure X) (ν : Measure Y) d) * hinv
  have hposPim : ∀ w : (X × Y) →ᵇ ℝ, (∀ z, 0 ≤ w z)
      → 0 ≤ (((-F (0, 1))⁻¹ • Λ) w) := by
    intro w hw
    rw [hsmul]
    have hΛw : 0 ≤ Λ w := by rw [hΛeq]; exact hpos w hw
    have hpos2 : (0:ℝ) ≤ (-F (0, 1))⁻¹ :=
      le_of_lt (inv_pos.mpr (neg_pos.mpr hαneg))
    exact mul_nonneg hpos2 hΛw
  have hlePim : (((-F (0, 1))⁻¹ • Λ) (mkBCF c hc)) ≤ Dstar + ε := by
    have hpos2 : (0:ℝ) < (-F (0, 1))⁻¹ := inv_pos.mpr (neg_pos.mpr hαneg)
    have hlt : ∀ t : ℝ, Dstar + ε < t
        → Λ (mkBCF c hc) + t * F (0, 1) < γ := by
      intro t ht
      have h := hUs _ (hmemCB t ht)
      rw [hdecomp] at h
      have h' : Λ (mkBCF c hc) + t * F (0, 1) < γ := h
      exact h'
    have hPimlt : ∀ t : ℝ, Dstar + ε < t →
        (((-F (0, 1))⁻¹ • Λ) (mkBCF c hc)) < t + (-F (0, 1))⁻¹ * γ := by
      intro t ht
      rw [hsmul]
      have h := hlt t ht
      have hmul := mul_lt_mul_of_pos_left h hpos2
      have hαne' : -F (0, 1) ≠ 0 := neg_ne_zero.mpr hαne
      have hinv : (-F (0, 1))⁻¹ * (-F (0, 1)) = 1 := inv_mul_cancel₀ hαne'
      have h2 : (-F (0, 1))⁻¹ * (t * F (0, 1)) = -t := by
        linear_combination (-t) * hinv
      have heq : (-F (0, 1))⁻¹ * (Λ (mkBCF c hc) + t * F (0, 1))
          = (-F (0, 1))⁻¹ * Λ (mkBCF c hc) - t := by
        calc (-F (0, 1))⁻¹ * (Λ (mkBCF c hc) + t * F (0, 1))
            = (-F (0, 1))⁻¹ * Λ (mkBCF c hc)
              + (-F (0, 1))⁻¹ * (t * F (0, 1)) := by ring
          _ = (-F (0, 1))⁻¹ * Λ (mkBCF c hc) + (-t) := by rw [h2]
          _ = (-F (0, 1))⁻¹ * Λ (mkBCF c hc) - t := by ring
      linarith
    have hle1 : (((-F (0, 1))⁻¹ • Λ) (mkBCF c hc))
        ≤ Dstar + ε + (-F (0, 1))⁻¹ * γ := by
      apply le_of_forall_gt_imp_ge_of_dense
      intro b hb
      have ht : Dstar + ε
          < Dstar + ε + (b - (Dstar + ε + (-F (0, 1))⁻¹ * γ)) / 2 := by
        have hδ : (0:ℝ) < b - (Dstar + ε + (-F (0, 1))⁻¹ * γ) := by linarith
        linarith
      have h := hPimlt _ ht
      linarith
    have hcorr : (-F (0, 1))⁻¹ * γ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hpos2) hγ0
    linarith
  have h1Pim : (((-F (0, 1))⁻¹ • Λ) 1) = 1 := by
    have h1 : (1 : (X × Y) →ᵇ ℝ) = PhiLM (1, 0) := by
      apply BoundedContinuousFunction.ext
      intro z
      rw [PhiLM_apply]
      have e1 : ((1, 0) : (X →ᵇ ℝ) × (Y →ᵇ ℝ)).1 z.1 = 1 := rfl
      have e2 : ((1, 0) : (X →ᵇ ℝ) × (Y →ᵇ ℝ)).2 z.2 = 0 := rfl
      have e3 : (1 : (X × Y) →ᵇ ℝ) z = 1 := rfl
      rw [e1, e2, e3]
      ring
    rw [h1]
    rw [hPimPhi]
    have hL1 : (dualValLM (μ : Measure X) (ν : Measure Y) (1, 0)) = 1 := by
      have e : (dualValLM (μ : Measure X) (ν : Measure Y) (1, 0))
          = (∫ x, ((1, 0) : (X →ᵇ ℝ) × (Y →ᵇ ℝ)).1 x ∂(μ : Measure X))
            + ∫ y, ((1, 0) : (X →ᵇ ℝ) × (Y →ᵇ ℝ)).2 y ∂(ν : Measure Y) := rfl
      rw [e]
      have e1 : (fun x => ((1, 0) : (X →ᵇ ℝ) × (Y →ᵇ ℝ)).1 x)
          = (fun _ => (1:ℝ)) := rfl
      have e2 : (fun y => ((1, 0) : (X →ᵇ ℝ) × (Y →ᵇ ℝ)).2 y)
          = (fun _ => (0:ℝ)) := rfl
      rw [e1, e2]
      have i1 : (∫ _, (1:ℝ) ∂(μ : Measure X)) = 1 := by simp
      have i0 : (∫ _, (0:ℝ) ∂(ν : Measure Y)) = 0 := by simp
      rw [i1, i0, add_zero]
    exact hL1
  exact ⟨(-F (0, 1))⁻¹ • Λ, hposPim, hPimPhi, hlePim, h1Pim⟩

/-- The first marginal of a finite measure is finite. -/
private instance isFiniteMeasure_map_fst
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure (X × Y)} [IsFiniteMeasure μ] :
    IsFiniteMeasure (μ.map Prod.fst) :=
  Measure.isFiniteMeasure_map μ Prod.fst

/-- The second marginal of a finite measure is finite. -/
private instance isFiniteMeasure_map_snd
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure (X × Y)} [IsFiniteMeasure μ] :
    IsFiniteMeasure (μ.map Prod.snd) :=
  Measure.isFiniteMeasure_map μ Prod.snd

/-- Pullback of a compactly supported function along `Prod.fst`. -/
private noncomputable def fstCC
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y]
    (f : C_c(X, ℝ)) : C_c(X × Y, ℝ) :=
  CompactlySupportedContinuousMap.continuousMapEquiv
    ⟨fun z => f z.1, f.toBoundedContinuousFunction.continuous.comp continuous_fst⟩

/-- Pullback of a compactly supported function along `Prod.snd`. -/
private noncomputable def sndCC
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y]
    (g : C_c(Y, ℝ)) : C_c(X × Y, ℝ) :=
  CompactlySupportedContinuousMap.continuousMapEquiv
    ⟨fun z => g z.2, g.toBoundedContinuousFunction.continuous.comp continuous_snd⟩

/-- A positive functional on the product gives a coupling via Riesz representation. -/
private theorem coupling_of_posFunctional
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CompactSpace X] [CompactSpace Y] [Nonempty X] [Nonempty Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (c : X × Y → ℝ) (hc : Continuous c)
    (Dstar ε : ℝ)
    (Pim : ((X × Y) →ᵇ ℝ) →ₗ[ℝ] ℝ)
    (hpos : ∀ w, (∀ z, 0 ≤ w z) → 0 ≤ Pim w)
    (hPhi : ∀ d, Pim (PhiLM d) = dualValLM (μ : Measure X) (ν : Measure Y) d)
    (hcost : Pim (mkBCF c hc) ≤ Dstar + ε)
    (hone : Pim 1 = 1) :
    ∃ π : ProbabilityMeasure (X × Y), IsCoupling μ ν π ∧
      (∫ p, c p ∂(π : Measure (X × Y))) ≤ Dstar + ε := by
  have eadd : ∀ g h : C_c(X × Y, ℝ), (g + h).toBoundedContinuousFunction
      = g.toBoundedContinuousFunction + h.toBoundedContinuousFunction := by
    intro g h
    apply BoundedContinuousFunction.ext
    intro z
    rfl
  have esmul : ∀ (a : ℝ) (g : C_c(X × Y, ℝ)), (a • g).toBoundedContinuousFunction
      = a • g.toBoundedContinuousFunction := by
    intro a g
    apply BoundedContinuousFunction.ext
    intro z
    rfl
  let ΛR : C_c(X × Y, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun g => Pim (g.toBoundedContinuousFunction)
      map_add' := fun g h => by
        change Pim ((g + h).toBoundedContinuousFunction)
          = Pim (g.toBoundedContinuousFunction) + Pim (h.toBoundedContinuousFunction)
        rw [eadd, map_add]
      map_smul' := fun a g => by
        change Pim ((a • g).toBoundedContinuousFunction)
          = a • Pim (g.toBoundedContinuousFunction)
        rw [esmul, map_smulₛₗ, RingHom.id_apply]
      monotone' := fun g h hgh => by
        change Pim (g.toBoundedContinuousFunction) ≤ Pim (h.toBoundedContinuousFunction)
        have hle : ∀ z, (g.toBoundedContinuousFunction) z
            ≤ (h.toBoundedContinuousFunction) z :=
          fun z => CompactlySupportedContinuousMap.le_def.mp hgh z
        have hnonneg : 0
            ≤ Pim (h.toBoundedContinuousFunction - g.toBoundedContinuousFunction) :=
          hpos _ (fun z => by
            rw [BoundedContinuousFunction.sub_apply]
            linarith [hle z])
        have hadd : Pim (h.toBoundedContinuousFunction - g.toBoundedContinuousFunction)
            = Pim (h.toBoundedContinuousFunction) - Pim (g.toBoundedContinuousFunction) := by
          rw [map_sub]
        linarith }
  have hΛR : ∀ g : C_c(X × Y, ℝ), ΛR g = Pim (g.toBoundedContinuousFunction) :=
    fun g => rfl
  set πM : Measure (X × Y) := RealRMK.rieszMeasure ΛR with hπM
  set one_cc : C_c(X × Y, ℝ) :=
    CompactlySupportedContinuousMap.continuousMapEquiv 1 with honecc
  have eBCFone : one_cc.toBoundedContinuousFunction = 1 := by
    apply BoundedContinuousFunction.ext
    intro z
    rfl
  have hmass : πM Set.univ = 1 := by
    have e1 : (∫ _, (1:ℝ) ∂πM) = (πM Set.univ).toReal := by
      rw [integral_const, smul_eq_mul, mul_one, measureReal_def]
    have e2 : (∫ _, (1:ℝ) ∂πM) = ΛR one_cc := by
      have hriesz := RealRMK.integral_rieszMeasure ΛR one_cc
      have e : (fun x : X × Y => one_cc x) = (fun _ => (1:ℝ)) :=
        funext fun z => rfl
      rw [← e]
      exact hriesz
    have h1 : (πM Set.univ).toReal = 1 := by
      rw [← e1, e2, hΛR, eBCFone]
      exact hone
    have hne : πM Set.univ ≠ ∞ := measure_ne_top πM _
    have h := ENNReal.ofReal_toReal hne
    rw [h1, ENNReal.ofReal_one] at h
    exact h.symm
  refine ⟨⟨πM, ⟨hmass⟩⟩, ?_, ?_⟩
  · constructor
    · change (μ : Measure X) = πM.map Prod.fst
      have hinter : ∀ f : C_c(X, ℝ), (∫ x, f x ∂(μ : Measure X))
          = ∫ x, f x ∂(πM.map Prod.fst) := by
        intro f
        have hfcont : Continuous (⇑f) := f.toBoundedContinuousFunction.continuous
        have hfmeas : AEStronglyMeasurable (⇑f) (πM.map Prod.fst) :=
          hfcont.aestronglyMeasurable
        have hmap : (∫ x, f x ∂(πM.map Prod.fst)) = ∫ z, f z.1 ∂πM :=
          integral_map measurable_fst.aemeasurable hfmeas
        have hriesz : (∫ z, f z.1 ∂πM) = ΛR (fstCC (Y := Y) f) :=
          RealRMK.integral_rieszMeasure ΛR (fstCC (Y := Y) f)
        have eBCF : (fstCC (Y := Y) f).toBoundedContinuousFunction
            = PhiLM (f.toBoundedContinuousFunction, 0) := by
          apply BoundedContinuousFunction.ext
          intro z
          change f z.1 = (PhiLM (f.toBoundedContinuousFunction, 0)) z
          rw [PhiLM_apply]
          change f z.1 = f z.1 + 0
          ring
        have hΛ : ΛR (fstCC (Y := Y) f)
            = Pim (PhiLM (f.toBoundedContinuousFunction, 0)) := by
          rw [hΛR, eBCF]
        have hPhi' := hPhi (f.toBoundedContinuousFunction, 0)
        have hL : (dualValLM (μ : Measure X) (ν : Measure Y)
            (f.toBoundedContinuousFunction, 0)) = ∫ x, f x ∂(μ : Measure X) := by
          have e : (dualValLM (μ : Measure X) (ν : Measure Y)
              (f.toBoundedContinuousFunction, 0))
              = (∫ x, f.toBoundedContinuousFunction x ∂(μ : Measure X))
                + ∫ y, (0 : Y →ᵇ ℝ) y ∂(ν : Measure Y) := rfl
          have z0 : (∫ y, (0 : Y →ᵇ ℝ) y ∂(ν : Measure Y)) = 0 := by
            have e0 : (fun y => (0 : Y →ᵇ ℝ) y) = (fun _ => (0:ℝ)) := rfl
            rw [e0]
            simp
          have ef : (fun x => f.toBoundedContinuousFunction x) = (fun x => f x) := rfl
          rw [e, z0, add_zero, ef]
        rw [hmap, hriesz, hΛ, hPhi']
        exact hL.symm
      exact MeasureTheory.Measure.ext_of_integral_eq_on_compactlySupported hinter
    · change (ν : Measure Y) = πM.map Prod.snd
      have hinter : ∀ g : C_c(Y, ℝ), (∫ y, g y ∂(ν : Measure Y))
          = ∫ y, g y ∂(πM.map Prod.snd) := by
        intro g
        have hgcont : Continuous (⇑g) := g.toBoundedContinuousFunction.continuous
        have hgmeas : AEStronglyMeasurable (⇑g) (πM.map Prod.snd) :=
          hgcont.aestronglyMeasurable
        have hmap : (∫ y, g y ∂(πM.map Prod.snd)) = ∫ z, g z.2 ∂πM :=
          integral_map measurable_snd.aemeasurable hgmeas
        have hriesz : (∫ z, g z.2 ∂πM) = ΛR (sndCC (X := X) g) :=
          RealRMK.integral_rieszMeasure ΛR (sndCC (X := X) g)
        have eBCF : (sndCC (X := X) g).toBoundedContinuousFunction
            = PhiLM (0, g.toBoundedContinuousFunction) := by
          apply BoundedContinuousFunction.ext
          intro z
          change g z.2 = (PhiLM (0, g.toBoundedContinuousFunction)) z
          rw [PhiLM_apply]
          change g z.2 = 0 + g z.2
          ring
        have hΛ : ΛR (sndCC (X := X) g)
            = Pim (PhiLM (0, g.toBoundedContinuousFunction)) := by
          rw [hΛR, eBCF]
        have hPhi' := hPhi (0, g.toBoundedContinuousFunction)
        have hL : (dualValLM (μ : Measure X) (ν : Measure Y)
            (0, g.toBoundedContinuousFunction)) = ∫ y, g y ∂(ν : Measure Y) := by
          have e : (dualValLM (μ : Measure X) (ν : Measure Y)
              (0, g.toBoundedContinuousFunction))
              = (∫ x, (0 : X →ᵇ ℝ) x ∂(μ : Measure X))
                + ∫ y, g.toBoundedContinuousFunction y ∂(ν : Measure Y) := rfl
          have z0 : (∫ x, (0 : X →ᵇ ℝ) x ∂(μ : Measure X)) = 0 := by
            have e0 : (fun x => (0 : X →ᵇ ℝ) x) = (fun _ => (0:ℝ)) := rfl
            rw [e0]
            simp
          have ef : (fun y => g.toBoundedContinuousFunction y) = (fun y => g y) := rfl
          rw [e, z0, zero_add, ef]
        rw [hmap, hriesz, hΛ, hPhi']
        exact hL.symm
      exact MeasureTheory.Measure.ext_of_integral_eq_on_compactlySupported hinter
  · change (∫ z, c z ∂πM) ≤ Dstar + ε
    set costCC : C_c(X × Y, ℝ) :=
      CompactlySupportedContinuousMap.continuousMapEquiv ⟨c, hc⟩ with hcostCC
    have hriesz : (∫ z, c z ∂πM) = ΛR costCC :=
      RealRMK.integral_rieszMeasure ΛR costCC
    have eBCF : costCC.toBoundedContinuousFunction = mkBCF c hc := by
      apply BoundedContinuousFunction.ext
      intro z
      rfl
    rw [hriesz, hΛR, eBCF]
    exact hcost

/--
Strong duality on nonempty compact metric Borel spaces: for continuous `c : X × Y → ℝ`, `inf_π ∫ c
dπ = sup_{φ,ψ} ∫ φ dμ + ∫ ψ dν` over couplings `π` and continuous potentials `φ, ψ` with `φ x + ψ y
≤ c (x,y)`.
Source: L. V. Kantorovich, On the Translocation of Masses (1942); English transl. J. Math. Sci. 133
(2006), 1381-1382, DOI 10.1007/S10958-006-0049-2; modern ref C. Villani, Topics in Optimal
Transportation (2003).

Proves `Wanted` entry `kantorovich_duality_compact`.
-/
theorem kantorovich_duality_compact
    {X Y : Type*}
    [MetricSpace X] [MetricSpace Y]
    [CompactSpace X] [CompactSpace Y]
    [Nonempty X] [Nonempty Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (c : X × Y → ℝ) (hc : Continuous c) :
    sInf (primalValues μ ν c) =
    sSup {r : ℝ | ∃ φ : X → ℝ, ∃ ψ : Y → ℝ,
      DualFeasible c φ ψ ∧
      r = (∫ x, φ x ∂(μ : Measure X)) + ∫ y, ψ y ∂(ν : Measure Y)} := by
  have hP : (primalValues μ ν c).Nonempty := primalValues_nonempty μ ν c
  have hD : {r : ℝ | ∃ φ : X → ℝ, ∃ ψ : Y → ℝ,
      DualFeasible c φ ψ ∧
      r = (∫ x, φ x ∂(μ : Measure X)) + ∫ y, ψ y ∂(ν : Measure Y)}.Nonempty :=
    dualValues_nonempty μ ν c hc
  apply le_antisymm
  · have hε : ∀ ε : ℝ, 0 < ε → sInf (primalValues μ ν c) ≤ sSup {r : ℝ |
        ∃ φ : X → ℝ, ∃ ψ : Y → ℝ,
        DualFeasible c φ ψ ∧
        r = (∫ x, φ x ∂(μ : Measure X)) + ∫ y, ψ y ∂(ν : Measure Y)} + ε := by
      intro ε hε
      obtain ⟨Pim, hpos, hPhi, hcost, hone⟩ := exists_posFunctional μ ν c hc ε hε
      obtain ⟨π, hcoup, hle⟩ :=
        coupling_of_posFunctional μ ν c hc _ ε Pim hpos hPhi hcost hone
      have hmem : (∫ p, c p ∂(π : Measure (X × Y))) ∈ primalValues μ ν c :=
        ⟨π, hcoup, rfl⟩
      have hbdd := primal_bddBelow μ ν c hc
      exact le_trans (csInf_le hbdd hmem) hle
    apply le_of_forall_gt_imp_ge_of_dense
    intro b hb
    have h := hε (b - sSup {r : ℝ | ∃ φ : X → ℝ, ∃ ψ : Y → ℝ,
      DualFeasible c φ ψ ∧
      r = (∫ x, φ x ∂(μ : Measure X)) + ∫ y, ψ y ∂(ν : Measure Y)}) (by linarith)
    linarith
  · apply csSup_le hD
    rintro r ⟨φ, ψ, hfeas, rfl⟩
    apply le_csInf hP
    rintro q ⟨π, hπ, rfl⟩
    obtain ⟨hφ, hψ, hle⟩ := hfeas
    exact dual_le_primal_of_isCoupling μ ν c hc φ ψ hφ hψ hle π hπ

end MathlibExt.MeasureTheory.OptimalTransport.KantorovichWanted
end

namespace OMA.Transport444535

open OMA.S_mo_444535 Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction NNReal

def origin : square := ⟨0, fun i => by constructor <;> norm_num⟩

instance squareNonempty : Nonempty square := ⟨origin⟩

theorem square_compact : IsCompact square := by
  let e := PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)
  have he : square = e ⁻¹' (univ.pi (fun _ : Fin 2 => Icc (0 : ℝ) 1)) := by
    ext x
    exact ⟨fun hx i _ => hx i, fun hx i => hx i (mem_univ i)⟩
  rw [he, e.isCompact_preimage]
  exact isCompact_univ_pi (fun _ => isCompact_Icc)

instance squareCompactSpace : CompactSpace square := isCompact_iff_compactSpace.mp square_compact

theorem square_convex : Convex ℝ square := by
  intro x hx z hz a b ha hb hab i
  change a * x i + b * z i ∈ Icc (0 : ℝ) 1
  exact (convex_Icc (0 : ℝ) 1) (hx i) (hz i) ha hb hab

theorem exists_radius : ∃ r : ℝ≥0, ∀ x : square, ‖(x : Point)‖ ≤ (r : ℝ) := by
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty : (univ : Set square).Nonempty)
    (continuous_subtype_val.norm.continuousOn : ContinuousOn (fun y : square => ‖(y : Point)‖) univ)
  exact ⟨‖(x : Point)‖₊, fun y => hx (mem_univ y)⟩

noncomputable def radius : ℝ≥0 := Classical.choose exists_radius

theorem norm_le_radius (x : square) : ‖(x : Point)‖ ≤ (radius : ℝ) :=
  Classical.choose_spec exists_radius x

abbrev Heights := square →ᵇ ℝ

theorem has_peak (b : Heights) (x : Point) :
    ∃ y : square, ∀ z : square, inner ℝ (z : Point) x - b z ≤ inner ℝ (y : Point) x - b y := by
  have hc : Continuous (fun z : square => inner ℝ (z : Point) x - b z) :=
    (continuous_subtype_val.inner continuous_const).sub b.continuous
  obtain ⟨y, _, hy⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
  exact ⟨y, fun z => hy (mem_univ z)⟩

noncomputable def envelope (b : Heights) (x : Point) : ℝ :=
  let y := Classical.choose (has_peak b x)
  inner ℝ (y : Point) x - b y

theorem le_envelope (b : Heights) (x : Point) (y : square) :
    inner ℝ (y : Point) x - b y ≤ envelope b x :=
  Classical.choose_spec (has_peak b x) y

theorem envelope_attained (b : Heights) (x : Point) :
    ∃ y : square, envelope b x = inner ℝ (y : Point) x - b y :=
  ⟨Classical.choose (has_peak b x), rfl⟩

theorem envelope_sub_le (b : Heights) (x z : Point) :
    envelope b x - envelope b z ≤ (radius : ℝ) * dist x z := by
  obtain ⟨y, hy⟩ := envelope_attained b x
  calc
    envelope b x - envelope b z ≤ inner ℝ (y : Point) (x - z) := by
      rw [hy, inner_sub_right]
      linarith [le_envelope b z y]
    _ ≤ ‖(y : Point)‖ * ‖x - z‖ := real_inner_le_norm _ _
    _ ≤ (radius : ℝ) * dist x z := by
      rw [dist_eq_norm]
      exact mul_le_mul_of_nonneg_right (norm_le_radius y) (norm_nonneg _)

theorem envelope_lipschitz (b : Heights) : LipschitzWith radius (envelope b) := by
  apply LipschitzWith.of_dist_le_mul
  intro x z
  rw [Real.dist_eq, abs_le]
  have h := envelope_sub_le b z x
  rw [dist_comm z x] at h
  exact ⟨by linarith, envelope_sub_le b x z⟩

theorem envelope_param_sub (b d : Heights) (x : Point) :
    envelope b x - envelope d x ≤ dist b d := by
  obtain ⟨y, hy⟩ := envelope_attained b x
  have h := BoundedContinuousFunction.dist_coe_le_dist (f := b) (g := d) y
  rw [Real.dist_eq, abs_le] at h
  linarith [le_envelope d x y, h.1]

noncomputable def potential (b : Heights) (x : Point) := envelope b x - envelope b 0

theorem support_of_contact (b : Heights) (x : Point) (y : square)
    (h : envelope b x = inner ℝ (y : Point) x - b y) :
    Supports (potential b) x (y : Point) := by
  intro z _
  unfold potential
  rw [h, inner_sub_right]
  linarith [le_envelope b z y]

theorem potential_is_square (b : Heights) : IsSquarePotential (potential b) := by
  have hc := (envelope_lipschitz b).continuous
  have hp : Continuous (potential b) := hc.sub continuous_const
  refine ⟨sub_self _, ⟨square_convex, ?_⟩, hp.continuousOn, ?_, ?_⟩
  · intro x hx z hz a t ha ht hat
    obtain ⟨y, hy⟩ := envelope_attained b (a • x + t • z)
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at hy
    simp only [potential, smul_eq_mul]
    nlinarith [mul_nonneg ha (sub_nonneg.mpr (le_envelope b x y)),
      mul_nonneg ht (sub_nonneg.mpr (le_envelope b z y)),
      congrArg (fun r : ℝ => r * (b y + envelope b 0)) hat]
  · intro x _
    obtain ⟨y, hy⟩ := envelope_attained b x
    exact ⟨y, y.property, support_of_contact b x y hy⟩
  · intro y _
    have hcont : Continuous (fun z : Point => potential b z - inner ℝ y z) :=
      hp.sub (continuous_const.inner continuous_id)
    obtain ⟨x, hx, hm⟩ := square_compact.exists_isMinOn ⟨0, origin.property⟩ hcont.continuousOn
    refine ⟨x, hx, fun z hz => ?_⟩
    have hz' : potential b x - inner ℝ y x ≤ potential b z - inner ℝ y z := hm hz
    rw [inner_sub_right]
    linarith

theorem potential_param_abs (b d : Heights) (x : Point) :
    |potential b x - potential d x| ≤ 2 * dist b d := by
  have h1 := envelope_param_sub d b x
  have h2 := envelope_param_sub d b 0
  rw [dist_comm d b] at h1 h2
  unfold potential
  exact abs_le.mpr ⟨by linarith [envelope_param_sub b d 0], by linarith [envelope_param_sub b d x]⟩

end OMA.Transport444535

namespace OMA.Transport444535

open OMA.S_mo_444535 Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction NNReal

def family : Set Heights := {b | b origin = 0 ∧ LipschitzWith radius b}

theorem family_nonempty : family.Nonempty := by
  refine ⟨0, rfl, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  change dist (0 : ℝ) 0 ≤ (radius : ℝ) * dist x y
  rw [dist_self]
  exact mul_nonneg radius.coe_nonneg dist_nonneg

theorem family_closed : IsClosed family := by
  have he : family = {b : Heights | b origin = 0} ∩
      ⋂ x : square, ⋂ y : square, {b : Heights | dist (b x) (b y) ≤ (radius : ℝ) * dist x y} := by
    ext b
    simp [family, lipschitzWith_iff_dist_le_mul]
  rw [he]
  exact (isClosed_eq (continuous_eval_const _) continuous_const).inter
    (isClosed_iInter fun x => isClosed_iInter fun y => isClosed_le
      ((continuous_eval_const x).dist
        (continuous_eval_const y)) continuous_const)

theorem family_compact : IsCompact family := by
  let M : ℝ := (radius : ℝ) * radius
  apply BoundedContinuousFunction.arzela_ascoli₂ (Icc (-M) M) isCompact_Icc family family_closed
  · intro b x hb
    have h := hb.2.dist_le_mul x origin
    rw [hb.1, Real.dist_eq, sub_zero] at h
    have hx : dist x origin = ‖(x : Point)‖ := by
      change dist (x : Point) 0 = _
      exact dist_zero_right _
    rw [hx] at h
    exact abs_le.mp (h.trans (mul_le_mul_of_nonneg_left (norm_le_radius x) radius.coe_nonneg))
  · apply Metric.equicontinuous_of_continuity_modulus (fun t : ℝ => (radius : ℝ) * t)
    · have h : Continuous (fun t : ℝ => (radius : ℝ) * t) := continuous_const.mul continuous_id
      simpa only [mul_zero] using h.tendsto (0 : ℝ)
    · intro x y b
      exact b.property.2.dist_le_mul x y

noncomputable def regularize (a : Heights) : Heights :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun y => potential a (y : Point),
      (((envelope_lipschitz a).continuous.sub continuous_const).comp continuous_subtype_val)⟩

theorem regularize_mem (a : Heights) : regularize a ∈ family := by
  refine ⟨sub_self _, LipschitzWith.of_dist_le_mul fun x z => ?_⟩
  change dist (envelope a (x : Point) - envelope a 0) (envelope a (z : Point) - envelope a 0) ≤ _
  rw [dist_sub_right]
  exact (envelope_lipschitz a).dist_le_mul _ _

noncomputable def defect (b : Heights) (xy : square × square) : ℝ :=
  envelope b (xy.1 : Point) + b xy.2 - inner ℝ (xy.2 : Point) (xy.1 : Point)

theorem defect_continuous (b : Heights) : Continuous (defect b) := by
  exact (((envelope_lipschitz b).continuous.comp (continuous_subtype_val.comp continuous_fst)).add
    (b.continuous.comp continuous_snd)).sub
      ((continuous_subtype_val.comp continuous_snd).inner (continuous_subtype_val.comp continuous_fst))

theorem defect_nonneg (b : Heights) (xy : square × square) : 0 ≤ defect b xy := by
  unfold defect
  linarith [le_envelope b (xy.1 : Point) xy.2]

theorem defect_regularize_le (a : Heights) (v : square → ℝ)
    (h : ∀ x y : square, inner ℝ (y : Point) (x : Point) ≤ a x + v y) (p : square × square) :
    defect (regularize a) p ≤ a p.1 + v p.2 - inner ℝ (p.2 : Point) (p.1 : Point) := by
  obtain ⟨z, hz⟩ := envelope_attained (regularize a) (p.1 : Point)
  obtain ⟨x, hx⟩ := envelope_attained a (p.2 : Point)
  have hl := le_envelope a (z : Point) p.1
  rw [real_inner_comm (z : Point) (p.1 : Point)] at hl
  have hv := h x p.2
  rw [real_inner_comm (x : Point) (p.2 : Point)] at hv
  change envelope (regularize a) (p.1 : Point) = inner ℝ (z : Point) (p.1 : Point) -
    (envelope a (z : Point) - envelope a 0) at hz
  change envelope (regularize a) (p.1 : Point) + (envelope a (p.2 : Point) - envelope a 0) - _ ≤ _
  linarith

theorem compact_integrable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {g : X → ℝ} (hg : Continuous g)
    (μ : Measure X) [IsFiniteMeasure μ] : Integrable g μ := by
  rw [← integrableOn_univ]
  exact hg.continuousOn.integrableOn_compact isCompact_univ

noncomputable def loss (π : Plan) (b : Heights) := ∫ p, defect b p ∂π.toMeasure

theorem loss_nonneg (π : Plan) (b : Heights) : 0 ≤ loss π b :=
  integral_nonneg (defect_nonneg b)

theorem loss_sub_le (π : Plan) (b d : Heights) : loss π b - loss π d ≤ 2 * dist b d := by
  have hbi := compact_integrable (defect_continuous b) π.toMeasure
  have hdi := compact_integrable (defect_continuous d) π.toMeasure
  unfold loss
  rw [← integral_sub hbi hdi]
  calc
    _ ≤ ∫ _, (2 * dist b d) ∂π.toMeasure := by
      apply integral_mono (hbi.sub hdi) (integrable_const _)
      intro p
      have h := BoundedContinuousFunction.dist_coe_le_dist (f := b) (g := d) p.2
      rw [Real.dist_eq, abs_le] at h
      change defect b p - defect d p ≤ _
      unfold defect
      linarith [envelope_param_sub b d (p.1 : Point), h.2]
    _ = _ := by simp

theorem loss_lipschitz (π : Plan) : LipschitzWith 2 (loss π) := by
  apply LipschitzWith.of_dist_le_mul
  intro b d
  rw [Real.dist_eq, abs_le]
  have h := loss_sub_le π d b
  rw [dist_comm d b] at h
  exact ⟨by push_cast; linarith, loss_sub_le π b d⟩

theorem loss_weak {ι : Type*} {S : ι → Plan} {π : Plan} {l : Filter ι}
    (h : Tendsto S l (𝓝 π)) (b : Heights) :
    Tendsto (fun i => loss (S i) b) l (𝓝 (loss π b)) :=
  (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h)
    (BoundedContinuousFunction.mkOfCompact ⟨defect b, defect_continuous b⟩)

theorem min_exists (π : Plan) : ∃ b ∈ family, IsMinOn (loss π) family b :=
  family_compact.exists_isMinOn family_nonempty (loss_lipschitz π).continuous.continuousOn

noncomputable def chosen (π : Plan) := Classical.choose (min_exists π)

theorem chosen_mem (π : Plan) : chosen π ∈ family := (Classical.choose_spec (min_exists π)).1

theorem chosen_min (π : Plan) {b : Heights} (hb : b ∈ family) :
    loss π (chosen π) ≤ loss π b := (Classical.choose_spec (min_exists π)).2 hb

theorem represents_of_zero (π : Plan) (b : Heights) (h : loss π b = 0) :
    RepresentsPlan (potential b) π := by
  have he := (integral_eq_zero_iff_of_nonneg (defect_nonneg b)
    (compact_integrable (defect_continuous b) π.toMeasure)).mp h
  filter_upwards [he] with xy hxy
  apply support_of_contact
  change envelope b (xy.1 : Point) + b xy.2 - inner ℝ (xy.2 : Point) (xy.1 : Point) = 0 at hxy
  linarith

end OMA.Transport444535

namespace OMA.Transport444535

open OMA.S_mo_444535 Set Filter MeasureTheory
open MathlibExt.MeasureTheory.OptimalTransport.KantorovichWanted
open scoped Topology BoundedContinuousFunction NNReal ENNReal

noncomputable def cost (p : square × square) : ℝ := ‖(p.1 : Point) - (p.2 : Point)‖ ^ 2

theorem cost_continuous : Continuous cost :=
  ((continuous_subtype_val.comp continuous_fst).sub (continuous_subtype_val.comp continuous_snd)).norm.pow 2

noncomputable def firstMarginal (π : Plan) : ProbabilityMeasure square :=
  π.map measurable_fst.aemeasurable

noncomputable def secondMarginal (π : Plan) : ProbabilityMeasure square :=
  π.map measurable_snd.aemeasurable

theorem densities_of_coupling {π σ : Plan} {f g : Point → ℝ≥0∞} (hπ : HasDensities π f g)
    (hσ : IsCoupling (firstMarginal π) (secondMarginal π) σ) : HasDensities σ f g := by
  obtain ⟨h1, h2⟩ := hσ
  change π.toMeasure.map Prod.fst = σ.toMeasure.map Prod.fst at h1
  change π.toMeasure.map Prod.snd = σ.toMeasure.map Prod.snd at h2
  have hf := congrArg (Measure.map (Subtype.val : square → Point)) h1
  have hg := congrArg (Measure.map (Subtype.val : square → Point)) h2
  simp only [Measure.map_map measurable_subtype_coe measurable_fst,
    Measure.map_map measurable_subtype_coe measurable_snd] at hf hg
  exact ⟨hf.symm.trans hπ.1, hg.symm.trans hπ.2⟩

theorem integrated_dual_bound (π : Plan) (u v : square → ℝ) (h : DualFeasible cost u v) :
    (∫ x, u x ∂(firstMarginal π).toMeasure) + (∫ y, v y ∂(secondMarginal π).toMeasure)
      ≤ quadraticCost π - 2 * loss π (chosen π) := by
  obtain ⟨hu, hv, huv⟩ := h
  let a : Heights := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => (‖(x : Point)‖ ^ 2 - u x) / 2, ((continuous_subtype_val.norm.pow 2).sub hu).div_const 2⟩
  let w (y : square) := (‖(y : Point)‖ ^ 2 - v y) / 2
  have hdot (x y : square) : inner ℝ (y : Point) (x : Point) ≤ a x + w y := by
    have H := huv x y
    change u x + v y ≤ ‖(x : Point) - (y : Point)‖ ^ 2 at H
    rw [norm_sub_sq_real, real_inner_comm (y : Point) (x : Point)] at H
    change _ ≤ (‖(x : Point)‖^2 - u x) / 2 + (‖(y : Point)‖^2 - v y) / 2
    linarith
  have hp (p : square × square) : u p.1 + v p.2 ≤ cost p - 2 * defect (regularize a) p := by
    have H := defect_regularize_le a w hdot p
    change _ ≤ (‖(p.1 : Point)‖ ^ 2 - u p.1) / 2 + (‖(p.2 : Point)‖ ^ 2 - v p.2) / 2 - _ at H
    unfold cost
    rw [norm_sub_sq_real, real_inner_comm (p.2 : Point) (p.1 : Point)]
    linarith
  have iu := compact_integrable (hu.comp continuous_fst) π.toMeasure
  have iv := compact_integrable (hv.comp continuous_snd) π.toMeasure
  have ic := compact_integrable cost_continuous π.toMeasure
  have ig := compact_integrable (defect_continuous (regularize a)) π.toMeasure
  have hi := integral_mono (iu.add iv) (ic.sub (ig.const_mul 2)) hp
  simp only [Pi.add_apply, Pi.sub_apply] at hi
  rw [integral_add iu iv, integral_sub ic (ig.const_mul 2), integral_const_mul] at hi
  change (∫ p, u p.1 ∂π.toMeasure) + (∫ p, v p.2 ∂π.toMeasure)
    ≤ quadraticCost π - 2 * loss π (regularize a) at hi
  change (∫ x, u x ∂π.toMeasure.map Prod.fst) + (∫ y, v y ∂π.toMeasure.map Prod.snd) ≤ _
  rw [integral_map measurable_fst.aemeasurable hu.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable hv.aestronglyMeasurable]
  linarith [chosen_min π (regularize_mem a)]

theorem optimal_zero {π : Plan} {f g : Point → ℝ≥0∞} (h : IsOptimalPlan π f g) :
    loss π (chosen π) = 0 := by
  let μ := firstMarginal π
  let ν := secondMarginal π
  let D : Set ℝ := {r | ∃ u v : square → ℝ, DualFeasible cost u v ∧
    r = (∫ x, u x ∂μ.toMeasure) + ∫ y, v y ∂ν.toMeasure}
  have hp : IsLeast (primalValues μ ν cost) (quadraticCost π) := by
    refine ⟨⟨π, ⟨rfl, rfl⟩, rfl⟩, ?_⟩
    rintro r ⟨σ, hs, rfl⟩
    exact h.2 σ (densities_of_coupling h.1 hs)
  have hd : quadraticCost π = sSup D :=
    hp.csInf_eq.symm.trans (kantorovich_duality_compact μ ν cost cost_continuous)
  have hne : D.Nonempty := by
    refine ⟨0, fun _ => 0, fun _ => 0, ⟨continuous_const, continuous_const, ?_⟩, by simp⟩
    intro x y
    change (0 : ℝ) + 0 ≤ ‖(x : Point) - (y : Point)‖ ^ 2
    simpa only [zero_add] using sq_nonneg ‖(x : Point) - (y : Point)‖
  have hb : sSup D ≤ quadraticCost π - 2 * loss π (chosen π) := by
    apply csSup_le hne
    rintro r ⟨u, v, hv, rfl⟩
    exact integrated_dual_bound π u v hv
  linarith [loss_nonneg π (chosen π)]

end OMA.Transport444535

namespace OMA.Transport444535

open OMA.S_mo_444535 Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

theorem consistency {π : Plan} (hz : loss π (chosen π) = 0)
    {S : ℕ → Plan} (hw : Tendsto S atTop (𝓝 π)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ φ : Point → ℝ, IsSquarePotential φ ∧ RepresentsPlan φ π ∧
      ∀ x ∈ square, |potential (chosen (S n)) x - φ x| < ε := by
  have hu := loss_weak hw (chosen π)
  rw [hz] at hu
  have hmin : Tendsto (fun n => loss (S n) (chosen (S n))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun n => loss_nonneg _ _) (fun n => chosen_min _ (chosen_mem π))
  by_contra hbad
  obtain ⟨s, hs, hsbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hbad)
  obtain ⟨b, _, t, ht, hb⟩ := family_compact.isSeqCompact
    (x := fun n => chosen (S (s n))) (fun n => chosen_mem _)
  let j := s ∘ t
  have hj : Tendsto j atTop atTop := hs.tendsto_atTop.comp ht.tendsto_atTop
  have hb' : Tendsto (fun n => chosen (S (j n))) atTop (𝓝 b) := hb
  have hd := tendsto_iff_dist_tendsto_zero.mp hb'
  have hd2 : Tendsto (fun n => 2 * dist (chosen (S (j n))) b) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul hd
  have hupper : Tendsto (fun n => loss (S (j n)) (chosen (S (j n))) +
      2 * dist (chosen (S (j n))) b) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, add_zero] using (hmin.comp hj).add hd2
  have hle : loss π b ≤ 0 :=
    le_of_tendsto_of_tendsto' (loss_weak (hw.comp hj) b) hupper (fun n => by
      have h := loss_sub_le (S (j n)) b (chosen (S (j n)))
      rw [dist_comm b] at h
      dsimp [Function.comp_def]
      linarith)
  have hz' := le_antisymm hle (loss_nonneg π b)
  obtain ⟨n, hn⟩ := ((tendsto_order.mp hd2).2 ε hε).exists
  apply hsbad (t n)
  exact ⟨potential b, potential_is_square b, represents_of_zero π b hz',
    fun x _ => (potential_param_abs (chosen (S (j n))) b x).trans_lt hn⟩

end OMA.Transport444535

open OMA.Transport444535

theorem OMA.solution : type_of% @OMA.S_mo_444535.main := by
  refine ⟨fun σ => potential (chosen σ), fun σ => potential_is_square (chosen σ), ?_⟩
  intro f g π _ _ hπ
  have hz := optimal_zero hπ
  exact ⟨represents_of_zero π (chosen π) hz, fun S hS ε hε => consistency hz hS ε hε⟩
