import Mathlib.Analysis.Convex.Function
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Recovering a Monge–Ampère potential from a numerical optimal transport plan

Source: MathOverflow question by Yly, https://mathoverflow.net/questions/444535
Credit: @lzhzju

The source asks how to recover a convex potential on the unit square from a
finite-precision plan for quadratic transport between densities `f` and `g`.
The exact equation is det D²φ = f / (g ∘ ∇φ), with the second boundary
condition. We use its transport formulation. The two marginal laws give the
prescribed masses, and the exact plan is concentrated on pairs (x,y) with
y in the subdifferential of φ at x. For the weak second boundary condition
the supporting pairs in the closed square project onto both copies of the
square. At interior points of differentiability the supporting slope is ∇φ(x).

The question leaves numerical accuracy unspecified. We interpret it as
consistency under weak convergence of probability plans, allowing discrete
data and plans spread away from a graph. Accuracy of the reconstructed
potential is measured uniformly on the square, relative to the family of
potentials compatible with the exact plan. Normalization fixes the additive
constant. Densities may vanish, so a plan can admit several normalized
potentials. The recovery rule takes only the observed plan as input.
-/

namespace OMA.S_mo_444535

open Filter MeasureTheory Set
open scoped ENNReal Topology

abbrev Point := EuclideanSpace ℝ (Fin 2)

def square : Set Point := {x | ∀ i, x i ∈ Icc (0 : ℝ) 1}

abbrev Plan := ProbabilityMeasure (square × square)

def HasDensities (π : Plan) (f g : Point → ℝ≥0∞) : Prop :=
  π.toMeasure.map (fun xy => (xy.1 : Point)) = (volume.restrict square).withDensity f ∧
  π.toMeasure.map (fun xy => (xy.2 : Point)) = (volume.restrict square).withDensity g

noncomputable def quadraticCost (π : Plan) : ℝ :=
  ∫ xy, ‖(xy.1 : Point) - (xy.2 : Point)‖ ^ 2 ∂π.toMeasure

def IsOptimalPlan (π : Plan) (f g : Point → ℝ≥0∞) : Prop :=
  HasDensities π f g ∧ ∀ σ : Plan, HasDensities σ f g → quadraticCost π ≤ quadraticCost σ

/-- The supporting-plane inequality expresses that y is a subgradient at x. -/
def Supports (φ : Point → ℝ) (x y : Point) : Prop :=
  ∀ z ∈ square, φ x + inner ℝ y (z - x) ≤ φ z

def IsSquarePotential (φ : Point → ℝ) : Prop :=
  φ 0 = 0 ∧ ConvexOn ℝ square φ ∧ ContinuousOn φ square ∧
    (∀ x ∈ square, ∃ y ∈ square, Supports φ x y) ∧
    (∀ y ∈ square, ∃ x ∈ square, Supports φ x y)

def RepresentsPlan (φ : Point → ℝ) (π : Plan) : Prop :=
  ∀ᵐ xy ∂π.toMeasure, Supports φ (xy.1 : Point) (xy.2 : Point)

theorem main :
    ∃ recover : Plan → Point → ℝ,
      (∀ σ, IsSquarePotential (recover σ)) ∧
      ∀ (f g : Point → ℝ≥0∞) (π : Plan), Measurable f → Measurable g →
        IsOptimalPlan π f g →
        RepresentsPlan (recover π) π ∧
        ∀ approx : ℕ → Plan, Tendsto approx atTop (𝓝 π) →
          ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
            ∃ φ : Point → ℝ, IsSquarePotential φ ∧ RepresentsPlan φ π ∧
              ∀ x ∈ square, |recover (approx n) x - φ x| < ε := by
  sorry

end OMA.S_mo_444535
