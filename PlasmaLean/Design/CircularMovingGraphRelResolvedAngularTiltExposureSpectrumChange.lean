/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumData
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesTrialCorrect

/-! # Differentiating a masked test for arbitrary finite and infinite exposures -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


namespace Exposure
namespace Spectrum

variable (a : Spectrum)
    {X Y : ℝ → Species.Phase → ℝ} {T η γ R : ℝ}

variable {r : ℝ}

def keepMask (j : Fin 6) : ℝ := if j ∈ a.lost then 0 else 1

def trialDecay (r : ℝ) (y : Species.Momentum) : ℝ :=
  2 * a.k y.1 / (max r ‖y.2‖)^3

def tilt (r t : ℝ) (y : Species.Momentum) :=
  a.keepMask y.1 * Real.exp (-a.trialDecay r y * t)

def tilted (r s : ℝ) (X : ℝ → Species.Phase → ℝ) (u : ℝ) (z : Species.Phase) :=
  a.tilt r (s-u) z.2 * X u z

def change (r s : ℝ) (X : ℝ → Species.Phase → ℝ) (u : ℝ) (z : Species.Phase) :=
  a.tilt r (s-u) z.2 * (deriv (fun t => X t z) u + a.trialDecay r z.2 * X u z)

theorem decay_cont (p : 0 < r) : Continuous (a.trialDecay r) := by
  apply continuous_prod_of_discrete_left.mpr
  intro i
  change Continuous (fun x : Space => 2 * a.k i / (max r ‖x‖)^3)
  exact continuous_const.div (continuous_const.max continuous_id.norm |>.pow 3)
    (fun x => (pow_pos (p.trans_le (le_max_left ..)) _).ne')

theorem scaled_cont (p : 0 < r) (s : ℝ) :
    Continuous (fun l : ℝ × Species.Phase => a.tilt r (s-l.1) l.2.2) :=
  ((continuous_of_discreteTopology (f:=a.keepMask)).comp
    (show Continuous (fun l : ℝ × Species.Phase => l.2.2.1) by fun_prop)).mul
    ((((a.decay_cont p).comp (show Continuous (fun l : ℝ × Species.Phase => l.2.2) by fun_prop)).neg.mul
      (continuous_const.sub continuous_fst)).rexp)

theorem tilted_deriv (h : Profile X) (r s u : ℝ) (z : Species.Phase) :
    HasDerivAt (fun t => a.tilted r s X t z) (a.change r s X u z) u := by
  have g := ((((hasDerivAt_id' u).const_sub s).const_mul (-a.trialDecay r z.2)).exp).const_mul
    (a.keepMask z.2.1)
  have b := ((h.time z).differentiable (by simp) u).hasDerivAt
  convert g.mul b using 1
  · rfl
  unfold change tilt
  ring

theorem change_cont (h : Profile X) (p : 0 < r) (s : ℝ) :
    Continuous (Function.uncurry (a.change r s X)) :=
  (a.scaled_cont p s).mul ((Trial.profile_deriv_cont h).add
    (((a.decay_cont p).comp (continuous_snd.comp continuous_snd)).mul h.cont))

theorem support_change (h : Profile X) (r s : ℝ) :
    ∃ D : Set Species.Phase, IsCompact D ∧ ∀ t z, z ∉ D → a.change r s X t z = 0 := by
  obtain ⟨R,_,y⟩ := h.cylinder
  refine ⟨_,cylinder_compact R R,fun t z a => ?_⟩
  have b : (fun u => X u z) = fun _ => 0 := funext fun u => (y u z a).1
  simp [change,(y t z a).1,b]

theorem weight_mem (h : Profile X) (p : 0 < r) (s u : ℝ) :
    MemLp (a.tilted r s X u) 2 Species.ν := by
  obtain ⟨R,_,y⟩ := h.cylinder
  exact (((a.scaled_cont p s).mul h.cont).comp (continuous_const (y:=u) |>.prodMk
    continuous_id)).memLp_of_hasCompactSupport (HasCompactSupport.intro
      (cylinder_compact R R) (fun z a => mul_eq_zero_of_right _ (y u z a).1))

theorem change_mem (h : Profile X) (p : 0 < r) (s t : ℝ) :
    MemLp (a.change r s X t) 2 Species.ν := by
  obtain ⟨D,c,e⟩ := a.support_change h r s
  exact ((a.change_cont h p s).comp (continuous_const (y:=t) |>.prodMk
    continuous_id)).memLp_of_hasCompactSupport (HasCompactSupport.intro c (e t))

theorem change_integrable (h : Profile X) (p : 0 < r) (s : ℝ) :
    Integrable (fun u => pack (a.change r s X u)) (volume.restrict (Ioc 0 s)) := by
  obtain ⟨D,c,e⟩ := a.support_change h r s
  exact (pack_joint (a.change_cont h p s) c e).integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem integrate_change (h : Trial X) (p : 0 < r) (u : 0 ≤ s) :
    (∫ t in Ioc 0 s, pack (a.change r s X t)) = pack (a.tilted r s X s) := by
  obtain ⟨D,c,e⟩ := a.support_change h.toProfile r s
  have b := a.change_cont h.toProfile p s
  apply ext_inner_left ℝ
  intro W
  rw [← integral_inner (a.change_integrable h.toProfile p s),
    Trial.pair_pack _ (a.weight_mem h.toProfile p s s)]
  refine Eq.trans ?_ ((integral_integral_swap (Trial.integrable_pair W b c e s)).trans ?_)
  · exact integral_congr_ae (ae_of_all _ fun t => Trial.pair_pack W (a.change_mem h.toProfile p s t))
  apply integral_congr_ae
  filter_upwards with z
  have m : Continuous (fun t => a.change r s X t z) := b.comp
    (continuous_id.prodMk continuous_const)
  rw [integral_const_mul,← intervalIntegral.integral_of_le u,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => a.tilted_deriv h.toProfile r s t z) (m.intervalIntegrable 0 s)]
  simp [tilted,h.init]

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
