/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Contract.EmbeddedSurfaces
public import PlasmaLean.Theory.Equilibrium.WallVirial
public import Mathlib.Tactic

/-!
# Exact traces and the energy cost of a weak magnetic pressure collar

A continuous stress solution may be joined across magnetic interfaces of
identical field and total-pressure trace. The sharp affine virial test for
constant total-pressure boundary traction forces vertical equipartition.
The external Hölder existence theorem and its chamber construction are
described in the companion manuscript.
-/

public section
noncomputable section
namespace PlasmaLean.Design.MarkedPressureCollar

open Contract Fields MeasureTheory Equilibrium.WallVirial

/-- The original embedded C1 certificate transfers under equality on the
parametrized marked surfaces, provided the new field is continuous at their
measurement loops. Both the line slope and the actual integral transfer. -/
theorem marked_trace {μ I ι : ℝ} {H B : Space → Space} {S : Set SurfaceData}
    (seed : EmbeddedCurrentFreeTransform μ H S I ι)
    (trace : ∀ s ∈ S, ∀ θ φ, B (cylPoint (s.R θ φ) φ (s.z θ φ)) =
      H (cylPoint (s.R θ φ) φ (s.z θ φ)))
    (cont : ∀ s ∈ S, ∀ θ, ContinuousAt B (s.loop θ)) :
    EmbeddedCurrentFreeTransform μ B S I ι := by
  refine { seed with field_continuous := cont, torus := ?_, current_le := ?_ }
  · intro s hs
    obtain ⟨torus, angle⟩ := seed.torus s hs
    refine ⟨{ torus with flow := ?_ }, angle⟩
    intro θ φ
    obtain ⟨c, hc⟩ := torus.flow θ φ
    exact ⟨c, (trace s hs θ φ) ▸ hc⟩
  · intro s hs
    have eq : s.current μ B = s.current μ H := by
      unfold SurfaceData.current loopCurrent poloidalCirculation lineIntegral
      congr 1
      apply intervalIntegral.integral_congr
      intro θ hθ
      exact congrArg (fun u => inner ℝ u (deriv (poloidalLoop s.R s.z s.φ₀) θ))
        (trace s hs θ s.φ₀)
    simpa only [eq] using seed.current_le s hs

/-- In a Euclidean frame with normal e₃, two arbitrary tangential normal
derivatives are in the kernel of the static MHD principal symbol on a
magnetic surface, after the pressure derivative is adjusted. -/
theorem characteristic_mark {μ : ℝ} (hμ : μ ≠ 0) (Bx By dx dy : ℝ) :
    ∃ dp : ℝ, (0 : ℝ) * dx = 0 ∧ (0 : ℝ) * dy = 0 ∧
      -(Bx * dx + By * dy) - μ * dp = 0 := by
  refine ⟨-(Bx * dx + By * dy) / μ, by simp, by simp, ?_⟩
  field_simp
  ring

/-- On a transverse disk, the same principal symbol instead determines all
normal derivatives, including pressure. -/
theorem transverse_symbol {μ Bn Bx By dx dy dz dp : ℝ} (hμ : μ ≠ 0) (hn : Bn ≠ 0)
    (div : dz = 0) (fx : Bn * dx = 0) (fy : Bn * dy = 0)
    (fz : -(Bx * dx + By * dy) - μ * dp = 0) : dx = 0 ∧ dy = 0 ∧ dz = 0 ∧ dp = 0 := by
  have hx := (mul_eq_zero.mp fx).resolve_left hn
  have hy := (mul_eq_zero.mp fy).resolve_left hn
  refine ⟨hx, hy, div, ?_⟩
  simpa [hx, hy, hμ] using fz

/-- The Euler-pressure conversion gives the physical MHD stress with the
correct sign. C is a constant in tesla squared. -/
theorem stress_conversion {μ : ℝ} (hμ : μ ≠ 0) (C pE : ℝ) (B : Vec3) (i j : Fin 3) :
    stress μ ((C - pE - squareStrength B / 2) / μ) B i j =
      (if i = j then C - pE else 0) - B i * B j := by
  simp only [stress]
  split_ifs
  · field_simp
    ring
  · rfl

/-- For a scalar weak stress test on two chamber interiors, the two
interface works cancel when their traces agree with opposite normals.
Smooth interface faces have zero volume and may be assigned to either side. -/
theorem glue_weak_test {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {left right : Set X} {work : X → ℝ} {seam exterior₁ exterior₂ : ℝ}
    (disjoint : Disjoint left right) (meas : MeasurableSet right)
    (il : IntegrableOn work left ν) (ir : IntegrableOn work right ν)
    (hl : (∫ x in left, work x ∂ν) = exterior₁ + seam)
    (hr : (∫ x in right, work x ∂ν) = exterior₂ - seam) :
    (∫ x in left ∪ right, work x ∂ν) = exterior₁ + exterior₂ := by
  rw [setIntegral_union disjoint meas il ir, hl, hr]
  ring

/-- Two points on the prescribed boundary with different vacuum strength
have different gas pressure for every constant of integration. -/
theorem pressure_trace_contrast {μ C M m pAtMax pAtMin : ℝ} (hμ : 0 < μ)
    (hMax : μ * pAtMax + M / 2 = C) (hMin : μ * pAtMin + m / 2 = C)
    (osc : m < M) : pAtMax < pAtMin ∧ 2 * μ * (pAtMin - pAtMax) = M - m := by
  constructor
  · apply lt_of_mul_lt_mul_left (a := μ)
    · linarith only [hMax, hMin, osc]
    · exact hμ.le
  · linarith only [hMax, hMin]

/-- Affine divergence tests on a closed chamber with constant normal
traction, for which all three diagonal wall moments coincide, determine
one third of the total magnetic energy in the vertical component. -/
theorem vertical_equipartition {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {μ : ℝ} {p : X → ℝ} {B : X → Vec3} {W : Fin 3 → Fin 3 → ℝ}
    (h : AffineBalance ν μ p B W) (h₁ : W 1 1 = W 0 0) (h₂ : W 2 2 = W 0 0) :
    3 * (∫ x, B x 2 ^ 2 ∂ν) = ∫ x, squareStrength (B x) ∂ν := by
  have hh := h.horizontal
  have hf := h.full
  rw [h₁] at hh
  rw [h₁, h₂] at hf
  linarith only [hh, hf]

/-- A componentwise Cauchy bound on overlap gives an energy distance at
every field amplitude. Variables b,h are RMS norms, cross the mixed
second moment and d² the measured mean squared difference. -/
theorem rms_separation {h b g d₂ cross : ℝ}
    (angle : cross ≤ g * b * h) (dist : d₂ = b ^ 2 + h ^ 2 - 2 * cross) :
    (1 - g ^ 2) * h ^ 2 ≤ d₂ := by
  nlinarith only [angle, dist, sq_nonneg (b - g * h)]

/-- At matched meridional flux the Hodge identity fixes the overlap and
sharpens the distance. The inequality stays meaningful as g approaches
the horizontal projection factor √(2/3). -/
theorem fixed_flux_separation {h b g d₂ : ℝ} (hh : 0 < h) (hb : 0 ≤ b) (hg : 0 ≤ g)
    (angle : h ^ 2 ≤ g * b * h) (dist : d₂ = b ^ 2 - h ^ 2) :
    (1 - g ^ 2) * h ^ 2 ≤ g ^ 2 * d₂ := by
  have bound : h ≤ g * b := by
    apply le_of_mul_le_mul_right (a := h)
    · simpa only [← sq] using angle
    · exact hh
  nlinarith only [mul_nonneg (sub_nonneg.mpr bound) (add_nonneg (mul_nonneg hg hb) hh.le),
    congrArg (g ^ 2 * ·) dist]

end PlasmaLean.Design.MarkedPressureCollar
