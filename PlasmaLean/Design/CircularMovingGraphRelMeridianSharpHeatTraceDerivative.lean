/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMeridianSharpHeatTraceTransfer

/-! # The kinetic trace differentiates the polarization primitive -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts Real
open scoped RealInnerProductSpace Interval ContDiff NNReal
namespace Conduction.Sections

variable {T t u h b M Z z : ℝ}


open PlanarResponse.Opening

variable {τ β c ε P₀ R₀ N Q L C Λ tol : ℝ}
    {w : Device τ β} {X : Rel.Kernel.Zone w.a c 1} {Y : Rel.Kernel.Zone w.a c 0.9}
    {par : Parameters} {s : Sensors} {angle : Fin 6 → ℝ → ℝ}
    {W : Set Space}
    {r : MeteredRun w.v w.H X Y ε par P₀ R₀ N Q L s angle W C Λ tol}

open Spatial

open Transit.Heat Transit.Heat.Signed
variable {α : Fin 6 → ℝ} {δ : ℝ}

variable {A K : ℝ}

theorem ContinuousSections.primitive (h : ContinuousSections r)
    (he : 0 < ε) (pl : 0 < Λ) (sh : SharpReading r z A)
    (ht : t ∈ Ioc (0:ℝ) 10) (hu : u ∈ Ioc (0:ℝ) 10) :
    (∫ s in t..u, instantCurrent r z s) = sharpFlux r t z - sharpFlux r u z := by
  rcases le_total t u with a|a
  · obtain ⟨lim,e,_⟩ := sh.transfer t (Ioc_subset_Icc_self ht) u (Ioc_subset_Icc_self hu) a
    exact (tendsto_nhds_unique (h.transfer_limit he pl ht hu a z) lim).trans e
  obtain ⟨lim,e,_⟩ := sh.transfer u (Ioc_subset_Icc_self hu) t (Ioc_subset_Icc_self ht) a
  rw [intervalIntegral.integral_symm,
    tendsto_nhds_unique (h.transfer_limit he pl hu ht a z) lim,e,neg_sub]

/-- At the final time the derivative is taken from within the pulse. -/
theorem ContinuousSections.derivativeWithin (h : ContinuousSections r)
    (he : 0 < ε) (pl : 0 < Λ) (sh : SharpReading r z A)
    (ht : t ∈ Ioc (0:ℝ) 10) :
    HasDerivWithinAt (fun u => sharpFlux r u z) (-instantCurrent r z t) (Ioc 0 10) t := by
  let G := fun s => instantCurrent r z (min s 10)
  have c : ContinuousOn G (Ioi 0) :=
    (h.time z).comp (show ContinuousOn (fun s : ℝ => min s 10) (Ioi 0) by fun_prop)
      (fun _ hx => ⟨lt_min hx (by norm_num),min_le_right _ _⟩)
  have e (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 10) : G s = instantCurrent r z s := by
    unfold G
    exact congrArg (instantCurrent r z) (min_eq_left hs.2)
  have d := intervalIntegral.integral_hasDerivAt_right (a:=t) (b:=t)
    IntervalIntegrable.refl (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi c t ht.1)
    (c.continuousAt (Ioi_mem_nhds ht.1))
  rw [e t ht] at d
  apply ((d.const_sub (sharpFlux r t z)).hasDerivWithinAt).congr
  · intro u hu
    have sub : [[t,u]] ⊆ Ioc (0:ℝ) 10 := by
      intro s hs
      rw [uIcc] at hs
      exact ⟨(lt_min ht.1 hu.1).trans_le hs.1,hs.2.trans (max_le ht.2 hu.2)⟩
    have k : EqOn G (instantCurrent r z) [[t,u]] := fun s hs => e s (sub hs)
    rw [intervalIntegral.integral_congr k,h.primitive he pl sh ht hu,sub_sub_cancel]
  rw [intervalIntegral.integral_same,sub_zero]

theorem ContinuousSections.derivative (h : ContinuousSections r)
    (he : 0 < ε) (pl : 0 < Λ) (sh : SharpReading r z A)
    (ht : t ∈ Ioo (0:ℝ) 10) :
    HasDerivAt (fun u => sharpFlux r u z) (-instantCurrent r z t) t :=
  (h.derivativeWithin he pl sh (Ioo_subset_Ioc_self ht)).hasDerivAt (Ioc_mem_nhds ht.1 ht.2)

/-- Every interior time has a genuine derivative. No convention for a
failed derivative is used on this domain. -/
theorem ContinuousSections.current_eq (h : ContinuousSections r)
    (he : 0 < ε) (pl : 0 < Λ) (sh : SharpReading r z A)
    (ht : t ∈ Ioo (0:ℝ) 10) :
    sectionCurrent r z t = instantCurrent r z t := by
  rw [sectionCurrent,(h.derivative he pl sh ht).deriv,neg_neg]

theorem ContinuousSections.section_limit (h : ContinuousSections r)
    (he : 0 < ε) (pl : 0 < Λ) (sh : SharpReading r z A)
    (ht : t ∈ Ioo (0:ℝ) 10) :
    Tendsto (Offset.mean (amperes r t) z) (𝓝[>] 0) (𝓝 (sectionCurrent r z t)) := by
  rw [h.current_eq he pl sh ht]
  exact h.limit t (Ioo_subset_Ioc_self ht) z

theorem ContinuousSections.joint_sectionCurrent (h : ContinuousSections r)
    (he : 0 < ε) (pl : 0 < Λ) {S : Set ℝ} (sh : ∀ z ∈ S, SharpReading r z A) :
    ContinuousOn (fun q : ℝ × ℝ => sectionCurrent r q.2 q.1)
      (Ioo (0:ℝ) 10 ×ˢ S) := by
  have m : Ioo (0:ℝ) 10 ×ˢ S ⊆ Ioc (0:ℝ) 10 ×ˢ (univ : Set ℝ) :=
    fun _ hx => ⟨Ioo_subset_Ioc_self hx.1,mem_univ _⟩
  exact (h.joint.mono m).congr fun y hy => h.current_eq he pl (sh y.2 hy.2) hy.1

theorem ContinuousSections.peak (h : ContinuousSections r)
    (he : 0 < ε) (pl : 0 < Λ) (sh : SharpReading r z A) (p : Peak r z K)
    (ht : t ∈ Ioc (0:ℝ) 10) : |instantCurrent r z t| ≤ K := by
  have a : Ioc (0:ℝ) 10 ∈ 𝓝[<] t :=
    mem_of_superset (Ioo_mem_nhdsLT ht.1) fun _ hy => ⟨hy.1,hy.2.le.trans ht.2⟩
  have c := (h.time z t ht).mono_of_mem_nhdsWithin a
  apply le_of_tendsto c.tendsto.abs
  filter_upwards [Ioo_mem_nhdsLT ht.1] with s hs
  have m : s ∈ Ioo (0:ℝ) 10 := ⟨hs.1,hs.2.trans_le ht.2⟩
  rw [←h.current_eq he pl sh m]
  exact p s m


end Conduction.Sections
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
