/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStackSmoothGreen

/-! # Reduction of pressure correction to classical scalar densities -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open Forms Construction.Flow

variable {K : Set Space} [CompactSpace ↥K] {n : ℕ} {μ : ℝ}
  {V : Submodule ℝ (Jet K n)}

variable {T X₁ X₂ Y₁ Y₂ : Type*}
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
  [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]

variable [CompleteSpace X₁] [CompleteSpace X₂] [CompleteSpace Y₁] [CompleteSpace Y₂]



open SmoothBoundary

namespace SmoothBoundary

/-- Exterior and interior Green identities tested on the common trace.
The coefficient q is a density with respect to angular Lebesgue measure. -/
def GreenTest (q : AnglePoint → ℝ) : Prop :=
  ∃ (v : AnglePoint → ℝ) (exterior interior : ℝ),
    0 ≤ exterior ∧ (exterior = 0 → q = 0) ∧ 0 ≤ interior ∧
    exterior = cell (q*v) ∧ cell (q*v) + interior = 0

theorem GreenTest.zero {q : AnglePoint → ℝ} (h : GreenTest q) : q = 0 := by
  obtain ⟨_,_,_,pe,kill,pi,he,hg⟩ := h
  exact kill (by linarith)

end SmoothBoundary

/-- A periodic C² weight suffices. Only its directional derivative is
tested by the Green identities, and only if the weight comes from a
shape kernel element annihilating the longitude and all dipoles. -/
theorem stack_density_pressure {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
    (incl : loopSpan K n μ ≤ V) (cl : IsClosed (V : Set (Jet K n)))
    {F : ((X₁ × X₂) × ℝ) × V → Y₁ × Y₂} {h : V}
    {L : X₁ × X₂ →L[ℝ] Y₁ × Y₂} {P : ℝ →L[ℝ] Y₁ × Y₂} {D : V →L[ℝ] Y₁ × Y₂}
    {Ω U : Set Space} {S₁ S₂ : AnglePoint → Space} {σ ν₀ : ℝ}
    {p : Z → T} {a : Z → ℝ} {b₀ ω : ℝ}
    {R : T →L[ℝ] Y₁ × Y₂}
    {r z : ℝ → ℝ → ℝ} (tor : PeriodicC2Torus r z) (thin : Thin r z)
    (small : ∀ x ∈ K, Metric.infDist x PhaseData.mirrorAxis < 1) (hp : 0 < μ)
    (frame : Z → Frame K)
    (hf : ContDiffAt ℝ 1 F (0,h)) (base : F (0,h) = 0)
    (df : HasFDerivAt F ((L.coprod P).coprod D) (0,h)) (fred : L.IsFredholm)
    (layer : h = b₀ • unitJet incl (link_ok small) + ∫ z, a z • dipoleJet incl (frame z) ∂ν)
    (rp : ∀ z, R (p z) = D (dipoleJet incl (frame z)))
    (irr : Irrational ω) (data : StackData Ω U S₁ S₂ σ ν₀ r z μ L P R (D (unitJet incl (link_ok small))) ω)
    (potential : T → AnglePoint → ℝ)
    (reg : ∀ t, ContDiff ℝ 1 (potential t) ∧ SmoothBoundary.Periodic (potential t))
    (weight : X₁ × X₂ → AnglePoint → ℝ)
    (rep : ∀ g, L g = 0 → data.B g (P 1) = 0 →
      ContDiff ℝ 2 (weight g) ∧ SmoothBoundary.Periodic (weight g) ∧
      ∀ t, data.B g (R t) = cell (weight g * along ω (potential t)))
    (trace : ∀ g, L g = 0 → data.B g (P 1) = 0 →
      ∀ q : AnglePoint → ℝ, q = along ω (weight g) → ContDiff ℝ 1 q →
      SmoothBoundary.Periodic q → cell q = 0 →
      (∀ z, cell (q * potential (p z)) = 0) → GreenTest q)
    {W : Set (((X₁ × X₂) × ℝ) × V)} (nw : W ∈ 𝓝 (0,h)) :
    ∃ (N : ℕ) (m : Fin N → Mount), (∀ i, LoopOK K (m i).line) ∧
      ∀ᶠ ρ : ℝ in 𝓝[>] 0, (∀ i, (m i).Clear K ρ) ∧
        Pairwise (fun i j => Disjoint ((m i).tube ρ) ((m j).tube ρ)) ∧
        ∃ (b : Fin N → ℝ) (x₁ : X₁) (x₂ : X₂) (s : ℝ) (z : V),
          (((x₁,x₂),s),z) ∈ W ∧ F (((x₁,x₂),s),z) = (0,0) ∧
          (∀ i, (∫ p in Metric.closedBall (0 : DiskPoint) ρ, (m i).density ρ (b i) p) = b i) ∧
          BoundedWinding μ (totalCurrent m ρ b) ∧
          (z : Jet K n) = jet K n (volumeField μ (totalCurrent m ρ b)) := by
  refine stack_smooth_pressure incl cl tor thin small hp frame hf base df fred layer rp irr data ?_ nw
  intro g ker lon ann t
  obtain ⟨cw,pw,eq⟩ := rep g ker lon
  have cw' : ContDiff ℝ 1 (weight g) := cw.of_le (by norm_num)
  have ibp (v : T) : data.B g (R v) = -cell (along ω (weight g) * potential v) :=
    (eq v).trans (parts cw' pw (reg v).1 (reg v).2 ω)
  have cq : ContDiff ℝ 1 (along ω (weight g)) :=
    (cw.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
  have green := trace g ker lon _ rfl cq (pw.along_per cw ω) (mean_zero cw' pw ω)
    (fun z => neg_eq_zero.mp ((ibp (p z)).symm.trans (ann z)))
  rw [ibp,green.zero,zero_mul]
  simp [cell]

end PlasmaLean.Circular.CoilControl
