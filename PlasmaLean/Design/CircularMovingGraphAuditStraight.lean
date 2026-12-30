/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditLabelledJumps
public import PlasmaLean.Design.CircularMovingGraphReferenceExistence
public import PlasmaLean.Design.CircularMovingGraphSolidAll
public import PlasmaLean.Design.CircularMovingGraphAuditStrength

/-! # Analytic straight charts with geometric azimuth and prescribed winding -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

open CoilControl

namespace ReferenceAudit

/-- The azimuth is the second coordinate. Positivity fixes the direction
of the flow. The two winding numbers remove the integral shear ambiguity. -/
structure Straight (R z : ℝ → ℝ → ℝ) (B : Space → Space) (ω : ℝ) : Prop where
  analytic : AnalyticOnNhd ℝ (torusMap R z) univ
  embedded : EmbeddedTorus R z
  positive : ∀ a u, 0 < R a u
  irrational : Irrational ω
  labels : Normalized R z
  velocity : ∃ c : Label, AnalyticOnNhd ℝ c univ ∧ ∀ q, 0 < c q ∧
    B (torusMap R z q) = c q • fderiv ℝ (torusMap R z) q (ω,1)

variable {R z : ℝ → ℝ → ℝ} {P : Poly} {B : Space → Space} {l κ b : ℝ}

theorem of_tangent (ak : AnalyticOnNhd ℝ (torusMap R z) univ)
    (emb : EmbeddedTorus R z) (pos : ∀ a u, 0 < R a u)
    (irr : Irrational κ) (lab : Normalized R z) (pl : 0 < l)
    (an : AnalyticOnNhd ℝ (B ∘ torusMap R z) univ)
    (vel : ∀ q, ∃ a : ℝ, 0 < a ∧ fderiv ℝ (torusMap R z) q (κ,1) = a • B (torusMap R z q)) :
    Straight R z (l • B) κ := by
  have speed (q) : ∃ c : ℝ, 0 < c ∧
      fderiv ℝ (torusMap R z) q (c • (κ,1)) = (B ∘ torusMap R z) q := by
    obtain ⟨a,pa,e⟩ := vel q
    exact ⟨a⁻¹,inv_pos.mpr pa,by rw [map_smul,e,inv_smul_smul₀ pa.ne']; rfl⟩
  obtain ⟨V,av,hv⟩ := wall_components ak emb.immersion an
    (fun q => (speed q).elim fun _ h => ⟨_,h.2⟩)
  refine ⟨ak,emb,pos,irr,lab,fun q => l * (V q).2,?_,?_⟩
  · exact fun q hq => analyticAt_const.mul (analyticAt_snd.comp (av q hq))
  intro q
  obtain ⟨c,pc,eq⟩ := speed q
  have e : V q = c • (κ,1) := emb.immersion q ((hv q).trans eq.symm)
  have b : (V q).2 = c := by simp [e]
  dsimp only
  rw [b]
  refine ⟨mul_pos pl pc,?_⟩
  rw [Pi.smul_apply,mul_smul,← map_smul,eq]
  rfl

theorem of_polynomial (ref : IrrationalTorus P R z κ)
    (ak : AnalyticOnNhd ℝ (torusMap R z) univ) (pl : 0 < l) :
    Straight R z (l • target P) κ := by
  refine of_tangent ak ref.2.2.2.2.1 (ref.2.1 1 one_pos).R_pos ref.1 ref.2.2.2.2.2.2.1 pl ?_ ?_
  · exact fun q h => (target_analytic P (ref.in_domain (mem_range_self q))).comp (ak q h)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,dk⟩ := ref
  intro q
  obtain ⟨a,pa,e,_⟩ := dk q
  exact ⟨a,pa,e⟩

theorem of_seed (seed : MarkedSeed (torusMap R z) (B ∘ torusMap R z) κ b)
    (emb : EmbeddedTorus R z) (pos : ∀ a u, 0 < R a u)
    (irr : Irrational κ) (lab : Normalized R z) (pl : 0 < l) :
    Straight R z (l • B) κ := by
  refine of_tangent seed.ak emb pos irr lab pl ?_ seed.vel
  rw [← seed.gradient]
  exact gradient_analytic seed.ak seed.af seed.imm

theorem of_face {i : CurvedFace} (pos : ∀ a u, 0 < i.R a u) (lab : Normalized i.R i.z)
    (pl : 0 < l) : Straight i.R i.z (l • i.Y) i.ω := by
  refine ⟨i.ak,i.emb,pos,i.irr,lab,fun q => l*i.speed q,
    fun q hq => analyticAt_const.mul (i.an q hq),fun q => ⟨mul_pos pl (i.pos.trans_le (i.le q)),?_⟩⟩
  change (l • i.Y) (i.toTestFace.map q) = _ • fderiv ℝ i.toTestFace.map q _
  rw [Pi.smul_apply,← i.vel,mul_smul,map_smul]

/-- Linear independence of the two physical, scaled traces on one interface. -/
def Frame (i : CurvedFace) (l : ℝ) : Prop :=
  ∀ q, (l • i.X) (i.toTestFace.map q) ≠ 0 ∧ ∀ c : ℝ,
    (l • i.Y) (i.toTestFace.map q) ≠ c • (l • i.X) (i.toTestFace.map q)

theorem scaled_frame (i : CurvedFace) (pl : 0 < l) : Frame i l := by
  intro q
  rw [Pi.smul_apply,smul_ne_zero_iff]
  refine ⟨⟨pl.ne',?_⟩,?_⟩
  · obtain ⟨U,V,_,_,u,_,det,_⟩ := i.frame
    intro e
    have m : U q = 0 := i.emb.immersion q (by rw [map_zero,u]; exact e)
    apply det q
    simp [InvariantGraph.area,m]
  intro c h
  rw [Pi.smul_apply,smul_comm c] at h
  apply frame_independent i q c
  have k := congrArg (fun v : Space => l⁻¹ • v) h
  simpa only [inv_smul_smul₀ pl.ne'] using k
end ReferenceAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
