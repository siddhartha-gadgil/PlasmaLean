/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphCutLedger

/-! # Sealed full-device measurements from compactly supported currents -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace Cuts

open Burn.Operating Bath.Burn Bath.Burn.Retain


open Metric

variable {A O E B W D : Set Space} {U : ℝ → Set Space} {M : ℝ}
    {ρ S : ℝ → Space → ℝ} {J : ℝ → Space → Space}

theorem no_flux (d : Regular D) {K : Set Space} (cp : IsCompact K) (sub : K ⊆ D)
    (off : ∀ t ∈ Retain.I, ∀ᵐ x ∂volume, x ∉ K → J t x = 0) :
    Trace D J (PulseRate.const 10 0) := by
  obtain ⟨δ,pδ,a⟩ := cp.exists_cthickening_subset_open d.op sub
  obtain ⟨C,pc,l⟩ := d.layer
  intro ε pe
  let t := min δ (min 1 (ε/(2*C)))
  have pt : 0 < t := by unfold t; positivity
  have tt : t ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨g,c,k,s,v,_,one⟩ := inner_test d pt
  have local_one (x) (hx : x ∈ K) : g =ᶠ[𝓝 x] fun _ => 1 := by
    apply one x (sub hx)
    intro h
    obtain ⟨y,hy,z⟩ := mem_thickening_iff.mp h
    have e : y ∈ D := a (mem_cthickening_of_dist_le _ x _ _ hx
      (by rw [dist_comm]; exact z.le.trans (min_le_left _ _)))
    rw [d.op.frontier_eq] at hy
    exact hy.2 e
  have zero (r) (hr : r ∈ Retain.I) : testFlux g J r = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [off _ hr] with x h
    by_cases m : x ∈ K
    · rw [(local_one _ m).fderiv_eq]
      simp
    simp [h m]
  refine ⟨g,c,k,s,v,?_,?_,?_⟩
  · let V := thickening t (frontier D)
    have m : MeasurableSet V := isOpen_thickening.measurableSet
    have y := (integrable_indicator_iff m).mpr (integrableOn_const (C := (1:ℝ))
      ((l t ⟨pt,tt⟩).trans_lt ENNReal.ofReal_lt_top).ne)
    have b : IntegrableOn (fun x => |1-g x|) D :=
      ((continuous_const.sub c.continuous).abs.continuousOn.integrableOn_compact
        d.bd.isCompact_closure).mono_set subset_closure
    refine lt_of_le_of_lt (integral_mono_ae b (y.mono_measure Measure.restrict_le_self) ?_) ?_
    · filter_upwards [ae_restrict_mem d.op.measurableSet] with x hx
      by_cases j : x ∈ V
      · rw [indicator_of_mem j,abs_of_nonneg (sub_nonneg.mpr (v x).2)]
        exact sub_le_self _ (v x).1
      rw [indicator_of_notMem j,(one x hx j).self_of_nhds]
      simp
    refine lt_of_le_of_lt (setIntegral_le_integral y (ae_of_all _ (fun _ =>
      indicator_nonneg (fun _ _ => by positivity) _))) ?_
    rw [integral_indicator m,setIntegral_const,smul_eq_mul,mul_one]
    have bnd := ENNReal.toReal_mono ENNReal.ofReal_ne_top (l t ⟨pt,tt⟩)
    rw [ENNReal.toReal_ofReal (mul_pos pc pt).le] at bnd
    refine bnd.trans_lt ?_
    have w : t ≤ ε/(2*C) := (min_le_right _ _).trans (min_le_right _ _)
    linarith [(le_div_iff₀ (by positivity : 0 < 2*C)).mp w]
  · apply intervalIntegrable_iff.mpr
    rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 10)]
    exact (integrableOn_zero).congr (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact (zero r (Ioc_subset_Icc_self hr)).symm)
  intro r hr u hu
  have eq := intervalIntegral.integral_congr (a := r) (b := u) (μ := volume)
    (f := testFlux g J) (g := fun _ => 0) (fun x hx => zero x (uIcc_subset_Icc hr hu hx))
  rw [eq]
  simpa [PulseRate.const] using pe


theorem Balance.sealed (b : Balance W 10 M ρ S J) (d : Regular D) (sub : D ⊆ W)
    {K : Set Space} (cp : IsCompact K) (inside : K ⊆ D)
    (off : ∀ t ∈ Retain.I, ∀ᵐ x ∂volume, x ∉ K → J t x = 0)
    {p : PulseRate 10} (tr : Trace D J p) (cont : ContinuousOn p.rate Retain.I) :
    ∀ t ∈ Retain.I, p.rate t = 0 := by
  have z (t) (ht : t ∈ Retain.I) : p.total t = 0 := by
    have a := b.trace_total d sub tr ht
    have u := b.trace_total d sub (no_flux d cp inside off) ht
    rw [PulseRate.total_const,mul_zero] at u
    linarith
  have interior (t) (ht : t ∈ Ioo (0:ℝ) 10) : p.rate t = 0 := by
    have a := Ioo_subset_Icc_self ht
    have m := Icc_mem_nhds ht.1 ht.2
    have c := cont.continuousAt m
    have d : HasDerivAt p.total (p.rate t) t :=
      intervalIntegral.integral_hasDerivAt_right (p.intervalIntegrable_prefix a)
        ((cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo _ ht) c
    have e : p.total =ᶠ[𝓝 t] fun _ => (0:ℝ) := Eventually.mono m fun _ hx => z _ hx
    exact d.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq e)
  have eq : EqOn p.rate (fun _ => 0) (Ioo (0:ℝ) 10) := fun _ hx => interior _ hx
  have e := eq.of_subset_closure cont continuousOn_const Ioo_subset_Icc_self
    (by rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 10)])
  exact fun _ hx => e hx

theorem ledger_of_support (n : Nested A O E B U) (sub : E ⊆ W) {s : Signals}
    (l : Laws A O E W M s) {h : PulseHistory 10}
    (read : ∀ r ∈ Ioc (0:ℝ) 1, Meter (U r) s (h.volume r))
    {K : Set Space} (cp : IsCompact K) (inside : K ⊆ E)
    (off : ∀ i, ∀ t ∈ Retain.I, ∀ᵐ x ∂volume, x ∉ K → s.current i t x = 0)
    (cont : ∀ i, ContinuousOn ((h.volume 1).species i).outwardRate Retain.I)
    (startup : (h.startupAbsorbed : ℝ) =
      50*Fusion.keV*((h.volume 1).species .electron).inventory 0)
    {p : Plant} (safe : p.Safe) (temp : h.wallTemperature = p.temp)
    (flux : h.wallHeatFlux = p.flux) (draw : h.drawnCycleElectric = p.drawn)
    (out : h.grossCycleElectric = 0) :
    Retain.SpatialLedger n.geometry (occupied O E) h := by
  apply ledger n sub l read _ startup safe temp flux draw out
  intro t ht i
  have a := (read 1 Retain.full_cut).outward i
  rw [n.last] at a
  simp only [pair,one_mul] at a
  exact (l.number i).sealed n.reg_E sub cp inside (off i) a (cont i) t ht

end Cuts
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
