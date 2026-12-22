/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallData
public import PlasmaLean.Design.CircularWallInverse

/-! # Frame estimates for the actual pressure traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open Stress PhaseData

theorem winding_frame {K X Y : Map3} {t x r β ω : ℝ}
    (ak : AnalyticOnNhd ℝ K univ) (imm : ∀ z, Function.Injective (fderiv ℝ K z))
    (ax : AnalyticOnNhd ℝ X univ)
    (vel : ∀ z, ∃ a : ℝ, 0 < a ∧ fderiv ℝ K z (ω,1) = a • X z)
    (tr : WindingTrace K X t x r β) (val : ∀ z, Y z = tr.X z)
    (gap : ∃ c : ℝ, 0 < c ∧ ∀ z, ∀ l : ℝ, c ≤ ‖Y z - l • X z‖) :
    WallFrame K X Y := by
  refine make_wall_frame ak imm ax (by rw [funext val]; exact tr.ax) ?_ ?_ ?_ gap
  · intro z
    obtain ⟨a,pa,e⟩ := vel z
    exact ⟨a⁻¹ • (ω,1),by rw [map_smul,e,inv_smul_smul₀ pa.ne']⟩
  · intro z
    obtain ⟨v,w,_,e,_⟩ := tr.flow z
    exact ⟨(v,w),e.trans (val z).symm⟩
  · intro z hz
    obtain ⟨a,_,e⟩ := vel z
    have h : (ω,1) = (0 : Plane) := imm z (by simpa [hz] using e)
    simpa using congrArg Prod.snd h

theorem inner_frame {p : Poly} {S w : ℝ → ℝ → ℝ} {W : Space → Space} {t x r β κ : ℝ}
    (o : IrrationalTorus p S w κ) (ak : AnalyticOnNhd ℝ (torusMap S w) univ)
    (sub : range (torusMap S w) ⊆ domain)
    (tr : WindingTrace (torusMap S w) (target p ∘ torusMap S w) t x r β)
    (val : ∀ z, W (torusMap S w z) = tr.X z)
    (gap : ∃ c : ℝ, 0 < c ∧ ∀ z, ∀ l : ℝ, c ≤ ‖W (torusMap S w z) - l • target p (torusMap S w z)‖) :
    WallFrame (torusMap S w) (target p ∘ torusMap S w) (W ∘ torusMap S w) := by
  obtain ⟨_,_,_,_,emb,_,_,_,_,_,_,_,_,_,_,dk⟩ := o
  refine winding_frame (ω := κ) ak emb.immersion ?_ ?_ tr val gap
  · intro z hz
    exact (target_analytic p (sub (mem_range_self z))).comp (ak z hz)
  intro z
  obtain ⟨a,pa,e,_⟩ := dk z
  exact ⟨a,pa,e⟩

end Persist

end PlasmaLean.Circular.Construction.Flow
