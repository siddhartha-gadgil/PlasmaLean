/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatTraceLimit

/-! # Uniform zero-width limits away from the start of the pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Transit.Heat.Signed

open Pulse Rel.Average Rel.Kernel Column.Change

variable {t u s h b R r z x y L a A K : ℝ}


open Bath Rel.Transfer Rel.Kernel.Local.Reaction Sample Transport MaxwellGroup PhaseMoment
variable {M N D J T ε : ℝ} {d : Calibrated} {par : Parameters}
    {f : ℝ → Space → Cell} {α : Fin 6 → ℝ} {i : Fin 6} {p X g : Space}
    {φ : Weight}

variable (σ : Detector a R)

variable (v : FlowData f α) {τ : ℝ}

include v in
theorem lag_change (pα : 0 < α i) (ps : 0 < s) :
    ∃ B ≥ (0:ℝ), ∀ {b c T t : ℝ}, 0 < b → 0 < c → T-t = s → ∀ z : ℝ,
      |measured f (trial σ T b z α i) t - measured f (trial σ T c z α i) t| ≤
        B * |b^2-c^2| := by
  obtain ⟨C,pC,h⟩ := probe_width σ (masses_pos i) pα ps v.D
  refine ⟨massCap R v.M v.D * C,mul_nonneg (massCap_nonneg _ v.pM _) pC,?_⟩
  intro b c T t pb pc l z
  rw [mul_assoc]
  exact paired_diff σ v.profiles pb pc pα v.pM (h l b c z)

theorem choose_time {C e : ℝ} (pe : 0 < e) (pt : 0 < τ) :
    ∃ s ∈ Ioc (0:ℝ) 1, s ≤ τ ∧ C * √s ≤ e := by
  have u : Tendsto (fun s => C * √s) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using ((continuous_sqrt.tendsto (0:ℝ)).const_mul C).mono_left
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  obtain ⟨s,b,h,l⟩ := ((u.eventually_lt_const pe).and
    ((eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one)).and
      (eventually_mem_set.mpr (Ioc_mem_nhdsGT pt)))).exists
  exact ⟨s,h,l.2,b.le⟩

theorem choose_small {B e : ℝ} (pe : 0 < e) :
    ∃ c > (0:ℝ), ∀ᶠ b in 𝓝[>] (0:ℝ), B * |b^2-c^2| ≤ e := by
  have c : Continuous (fun t : ℝ => B * t^2) := by fun_prop
  have u : Tendsto (fun t => B*t^2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have j := u.abs.eventually_lt_const (show |(0:ℝ)| < e/2 by rw [abs_zero]; positivity)
  obtain ⟨d,l,q⟩ := (j.and (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin)).exists
  refine ⟨d,q,?_⟩
  filter_upwards [j] with b hb
  apply le_trans (mul_le_mul_of_nonneg_right (le_abs_self B) (abs_nonneg _))
  rw [←abs_mul,mul_sub]
  exact (abs_sub _ _).trans ((add_le_add hb.le l.le).trans_eq (add_halves e))

include v in
/-- No choice of a representative on a measure-zero section enters
this limit. The convergence is uniform in the whole offset axis. -/
theorem approximate_read (pα : 0 < α i) (pt : 0 < τ) :
    Approximable (window τ) (fun b y => readAt σ f α i b y.1 y.2) := by
  obtain ⟨C,_,comp⟩ := comparison σ v pα
  intro e pe
  have p : 0 < e/3 := by positivity
  obtain ⟨s,hs,l,k⟩ := choose_time (C:=C) p pt
  obtain ⟨B,_,j⟩ := lag_change σ v pα hs.1
  obtain ⟨c,pc,small⟩ := choose_small (B:=B) p
  refine ⟨_,read_joint σ v pc pα pt.le,?_⟩
  filter_upwards [small,self_mem_nhdsWithin] with b hb pb y hy
  rcases y with ⟨T,z⟩
  have hT : T ∈ Icc τ (10:ℝ) := hy.1
  have h (u : ℝ) (pu : 0 < u) :
      |readAt σ f α i u T z - measured f (trial σ T u z α i) (T-s)| ≤ e/3 := by
    have a := comp pu (sub_nonneg.mpr (l.trans hT.1)) (sub_le_self T hs.1.le)
      hT.2 (by linarith [hs.2]) z
    rw [sub_sub_cancel] at a
    exact a.trans k
  have g := (j pb pc (show T-(T-s) = s by ring) z).trans hb
  have n := h c pc
  rw [abs_sub_comm] at n
  exact (abs_sub_le _ (measured f (trial σ T b z α i) (T-s)) _).trans
    ((add_le_add (h b pb) ((abs_sub_le _ (measured f (trial σ T c z α i) (T-s)) _).trans
      (add_le_add g n))).trans_eq (by ring))


end Conduction.Transit.Heat.Signed
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
