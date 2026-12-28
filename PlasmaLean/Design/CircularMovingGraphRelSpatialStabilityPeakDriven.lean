/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakFree

/-! # A cutoff-independent resolved bound on the driven screen -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species Average RelJump
open scoped NNReal ENNReal
open Cone Kernel.Local.Reaction Planar

namespace Column

variable {T e L C D K M P Z : ℝ} {par : Parameters} {d : Calibrated}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {v₀ : ℝ → Cell}
    {g : Fin 6 → ℝ × ℝ → Space → ℝ} {Y : Screen} {l r : Seed (charges e)}


private theorem screen_bound {Y : Screen} (a : Continuous Y) (p : 0 < T)
    (k : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) T), ∀ᵐ z, ‖Y (t,z)‖ ≤ K)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) T) (z : ℝ) : ‖Y (t,z)‖ ≤ K := by
  have j := Measure.dense_of_ae ((ae_restrict_iff' measurableSet_Ioc).mp k)
  have m (x : ℝ) (hx : x ∈ Ioo (0:ℝ) T) : ‖Y (x,z)‖ ≤ K := by
    by_contra! h
    obtain ⟨s,⟨hs,l⟩,b⟩ := j.inter_open_nonempty
      (Ioo (0:ℝ) T ∩ {s | K < ‖Y (s,z)‖}) (isOpen_Ioo.inter
      (isOpen_lt continuous_const (by fun_prop))) ⟨x,hx,h⟩
    have e := Measure.dense_of_ae (b (Ioo_subset_Ioc_self hs))
    exact (not_le.mpr l) ((isClosed_le (f:=fun y => ‖Y (s,y)‖) (g:=fun _ => K)
      (by fun_prop) continuous_const).closure_subset (e z))
  have y : t ∈ closure (Ioo (0:ℝ) T) := by rwa [closure_Ioo p.ne]
  exact closure_minimal (t:={s : ℝ | ‖Y (s,z)‖ ≤ K}) (fun _ l => m _ l)
    (isClosed_le (by fun_prop) continuous_const) y

/-- This controls every point of the driven field of an existing planar
realization, including both endpoints. Only the oscillation and launch
envelopes enter the constant. -/
theorem Realization.offset_driven (a : Realization T e M P D Z L d par angle H l r)
    (f : Fits l M P) (j : Fits r M P) {b : Space} (h : ∀ x, ‖H x - b‖ ≤ K) :
    ∀ t ∈ Icc 0 T, ∀ x, ‖a.Y (t,x)‖ ≤ drivenEnvelope e M P K T par := by
  obtain ⟨_,lip⟩ := a.solution.lipschitz
  refine screen_bound lip.continuous a.pt ?_
  have i : Line.Incident (fun x => H x - b) K := ⟨a.incident.1.sub measurable_const,h⟩
  filter_upwards [Measure.ae_ae_of_ae_prod a.solution.identify,ae_restrict_mem measurableSet_Ioc]
    with s hx hs
  have v := Ioc_subset_Icc_self hs
  have z := a.solution.throughout a.pt a.incident a.sing _ v
  have k := z.offset_driven b (a.solution.bounds.prefix hs.2) v.1 i (lineLaunch_energy l r Z)
    (lineLaunch_neutral _ _ _)
  have c : Kinetic.ceiling e (launchCeiling l r+K^2/2) (3899*par.rate) s ≤
      Kinetic.ceiling e (launchCeiling l r+K^2/2) (3899*par.rate) T := by
    have u := par.nonneg.2.2.2
    have u' := launchCeiling_nonneg l r
    have l := v.1
    have w := v.2
    unfold Kinetic.ceiling
    gcongr
  filter_upwards [k,hx] with x h e
  rw [e,Prod.norm_def]
  exact ((max_le h.1 h.2).trans c).trans (driven_le f j a.pt.le)

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
