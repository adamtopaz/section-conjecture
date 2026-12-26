import SectionConjecture.LogBound.PlaneAnchor.MarkedPlane
import SectionConjecture.LogBound.PlaneAnchor.PeriodRows
import SectionConjecture.LogBound.PlaneAnchor.LimitingPeriod

/-!
# The untwisted period in the given Betti marking

At each point of each sheet the paths are dual to the actual flat marking.
They can be chosen locally. The subdivision uses one path and one set of
cuts per row. No basis assertion about the de Rham columns is used.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneTest.MarkedPlane

open AlgebraicGeometry Filter Topology
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open Geo PlaneAnchor

variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n] (P : MarkedPlane H n)
  {k : n → ℕ}

/-- One set of loops in the prescribed marking realizing all of the pieces. -/
def Subdivides (s : H.Mark) (F : ∀ i, n → Fin (k i) → ℝ → ℂ) : Prop :=
  ∃ (L : GeometricLoop (Cell.singleMap P.j) P.m s)
    (c : SFT.Cart (Sp.map (H.eval s)) L.Y P.V),
    L.v = Cell.Along.singleCart c ∧ ∀ i,
      Nonempty (Pieces (fun j => chartDensity (L.path i) (c.hom.appTop.hom P.x)
        (c.hom.appTop.hom P.y) (c.hom.appTop.hom P.p) (c.hom.appTop.hom P.q)
        (c.hom.appTop.hom (P.A j))) (F i))

variable [Comparison] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {x : X} {w : X → ℂ} {s : X → ℂ → H.Mark}
  {F : ∀ i, n → Fin (k i) → X → ℂ → ℝ → ℂ}
  {U B : ∀ i, n → Fin (k i) → X → ℂ}

omit [NormedSpace ℂ X] in
/-- The matrix in the expansion is the one attached to the full family. -/
theorem readsPieces (sub : ∀ᶠ y in 𝓝 x, ∀ τ, Complex.exp (Node.spin * τ) = w y →
    P.Subdivides (s y τ) (fun i j r => F i j r y τ)) :
    ReadsPieces w (fun y τ => P.matrix (s y τ)) F x := by
  filter_upwards [sub] with y hy
  intro τ hτ
  obtain ⟨L, c, hv, h⟩ := hy τ hτ
  refine ⟨fun i j => chartDensity (L.path i) (c.hom.appTop.hom P.x)
    (c.hom.appTop.hom P.y) (c.hom.appTop.hom P.p) (c.hom.appTop.hom P.q)
    (c.hom.appTop.hom (P.A j)), fun i => ⟨h i, ?_⟩⟩
  exact P.matrix_on _ L c hv i

/-- The factor on the right is independent of the logarithmic sheet. -/
theorem untwist {N : Matrix n n ℂ} (hN : N * N = 0)
    (sub : ∀ᶠ y in 𝓝 x, ∀ τ, Complex.exp (Node.spin * τ) = w y →
      P.Subdivides (s y τ) (fun i j r => F i j r y τ))
    (h : ∀ i j r, Expansion x w (F i j r) (U i j r) (B i j r))
    (unit : IsUnit (assemble U x))
    (turn : ∀ᶠ y in 𝓝 x, ∀ τ, Complex.exp (Node.spin * τ) = w y →
      P.matrix (s y (τ + 1)) = (1 + N) * P.matrix (s y τ)) :
    (∀ i j, AnalyticAt ℂ (fun y => assemble U y i j) x) ∧
    ∀ᶠ y in 𝓝 x, IsUnit (assemble U y) ∧ ∀ τ, Complex.exp (Node.spin * τ) = w y →
      P.matrix (s y τ) = (1 + τ • N) * assemble U y ∧ IsUnit (P.matrix (s y τ)) :=
  ⟨analytic_assemble fun i j r => (h i j r).regular,
    period_factor hN h (P.readsPieces sub) unit turn⟩

end SectionConjecture.LogBound.PlaneTest.MarkedPlane
