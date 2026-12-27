/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallWeightCorrected

/-! # Weighted minimization and linear response in a fixed conducting wall -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton
open PhaseData Stress Metric Persist
namespace Persist.GraphMetric
open CoilControl SmoothBoundary Frequency CurvedFace
open scoped RealInnerProductSpace


namespace WallVacuum

/-- Characterization of the pulled-back minimizer at a prescribed magnetic
flux weight. Its competitors have all the original closed-test moments. -/
def WeightedLeast (D : Set Space) (B : Space → Space)
    (W : ShellL2 D →L[ℝ] ShellL2 D) (u : ShellL2 D) :=
  Same D B u ∧ (∀ z : ShellL2 D, Invisible D z → ⟪W u,z⟫ = 0) ∧
    ∀ v : ShellL2 D, Same D B v → v ≠ u → ⟪W u,u⟫ < ⟪W v,v⟫

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : X →ₗ[ℝ] (Space → Space)) {L : Set Space} (t : X)
    {D Ω P : Set Space} {H : Space → Space}

/-- The exact Piola metric gives a differentiable fixed-moment minimizer near
the identity. Adding the first-order Eulerian transport term gives (W2). -/
theorem wall_weight (cl : IsCompact L)
    (sm : ContDiff ℝ 2 (fun p : X × Space => F p.1 p.2))
    (fix : ∀ t x, x ∉ L → F t x = 0)
    (cp : IsCompact (closure D)) (md : MeasurableSet D)
    (vac : VacuumField Ω H) (sub : closure D ⊆ Ω)
    (a : HarmonicSide P) (ext : D ⊆ P) (closed : closure (interior P) = P) :
    let B := H + a.Y
    ∃ (b : MemLp B 2 (volume.restrict D))
      (q : MemLp (frozen (F t) B) 2 (volume.restrict D))
      (W : ℝ → ShellL2 D →L[ℝ] ShellL2 D) (u : ℝ → ShellL2 D),
      W 0 = ContinuousLinearMap.id ℝ _ ∧ u 0 = b.toLp B ∧
      (∀ᶠ r in 𝓝 (0:ℝ), FluxWeight F (r • t) D (W r) ∧ WeightedLeast D B (W r) (u r)) ∧
      HasDerivAt u (-(invisibleSpace D).starProjection (q.toLp _)) 0 ∧
      HasDerivAt (fun r => u r + r • q.toLp _) (project D (q.toLp _)) 0 := by
  intro B
  obtain ⟨cb,curl,div⟩ := corrected_local vac sub a ext closed
  have cv : ContDiff ℝ 1 (F t) :=
    (sm.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).comp (contDiff_const.prodMk contDiff_id)
  have b : MemLp B 2 (volume.restrict D) :=
    (shell_mem cp (cb.continuousOn.mono sub)).mono_measure
      (Measure.restrict_mono subset_closure le_rfl)
  have q := frozen_local_mem cp vac.isOpen sub cv cb
  have hb := corrected_visible cp md vac sub a ext b
  obtain ⟨W,T,e,d,flux,rate⟩ := weights F t D cl sm fix
  let u (r) := Weighted.solution (invisibleSpace D) (W r) (b.toLp B)
  have tr : HasDerivAt (fun r => u r + r • q.toLp _) (project D (q.toLp _)) 0 := by
    apply eulerian_rate cp md vac.isOpen sub cb cv curl div b q d e
    filter_upwards [rate (b.toLp B),b.coeFn_toLp] with x hx he
    rw [hx,he]
  refine ⟨b,q,W,u,e,by unfold u; rw [e,Weighted.at_id],?_,?_,tr⟩
  · have lim : Tendsto W (𝓝 0) (𝓝 (ContinuousLinearMap.id ℝ _)) := e ▸ d.continuousAt.tendsto
    filter_upwards [flux,lim.eventually (Weighted.near (invisibleSpace D))] with r h j
    obtain ⟨mem,orth⟩ := Weighted.equations j.1 hb
    exact ⟨h,(same_iff cp b _).mpr mem,
      fun z hz => Submodule.inner_left_of_mem_orthogonal ((mem_iff cp z).mpr hz) orth,
      fun v hv ne => Weighted.unique j.1 hb j.2 (h.symmetric F _ D)
        ((same_iff cp b _).mp hv) ne⟩
  · have r := tr.sub ((hasDerivAt_id' (0:ℝ)).smul_const (q.toLp _))
    have s : (fun r => u r + r • q.toLp _) - (fun r : ℝ => r • q.toLp _) = u := by
      funext r
      simp
    rw [s,one_smul] at r
    change HasDerivAt u (q.toLp _ - (invisibleSpace D).starProjection (q.toLp _) - q.toLp _) 0 at r
    rwa [sub_right_comm,sub_self,zero_sub] at r

end WallVacuum

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
