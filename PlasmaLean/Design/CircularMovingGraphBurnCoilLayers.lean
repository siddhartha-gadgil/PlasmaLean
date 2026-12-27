/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnContractPulse
public import PlasmaLean.Design.CircularMovingGraphCoilWeak

/-! # Temperatures and pressure of the nominal comparison layers -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Burn.Operating

open MeasureTheory Set Bath.Burn PlasmaLean.Contract Fields

/-- Pressure in pascals from the charged energy per initial electron, including fast helium. -/
def Layer.pascal (a : Layer) (n t : ℝ) :=
  n * Fusion.keV * (2 / 3 * ((a.x t).thermal + (a.x t).WF))

theorem Layer.pascal_eq (a : Layer) (n t : ℝ) :
    a.pascal n t = n * Fusion.keV * 30 := by
  unfold pascal State.thermal State.WE
  ring

theorem Nominal.launch {q : ℝ} {a : Layer} (h : Nominal q a) :
    ∀ i, a.temp i 0 = 15 := by
  obtain ⟨T,ht,u,v,c,e,_⟩ := h
  have hz := a.pulse.bounds 0 (by norm_num)
  obtain ⟨hb,hf,hl⟩ := a.pulse.initial
  have ha : (a.x 0).ash = 0 := by linarith [hz.ash.1,hz.stock]
  have hw : (a.x 0).WF = 0 := by linarith [hz.alpha.1,hz.alpha.2]
  intro i
  rw [e]
  cases i
  · simp [temperatures,c.d.init₁,c.first.mean]
    norm_num
  · simp [temperatures,c.d.init₂,c.second.mean]
    norm_num
  · norm_num [temperatures,State.u,State.WE,State.e,hb,hf,hl,ha,hw]

/-- The operating weights count initial electrons on the actual nested sets. -/
structure Geometry.Matches (g : Geometry) (A O : Set Space) : Prop where
  total : g.V = volume.real O
  fraction : g.θ = volume.real A / volume.real O
  innerCount : g.core 1 = 10^20 * volume.real A
  shellCount : g.shell 1 = 9 * 10^19 * volume.real (O \ A)

theorem matching_geometry {A O : Set Space} (oa : IsOpen A) (oo : IsOpen O)
    (co : IsCompact (closure O)) (nest : closure A ⊆ O)
    (ne : A.Nonempty) (proper : O ≠ univ) :
    ∃ g : Geometry, g.Matches A O := by
  have sub : A ⊆ O := subset_closure.trans nest
  have fin : volume O ≠ ⊤ :=
    ((measure_mono subset_closure).trans_lt co.measure_lt_top).ne
  have a : 0 < volume.real A :=
    ENNReal.toReal_pos (oa.measure_pos volume ne).ne'
      ((measure_mono sub).trans_lt (lt_top_iff_ne_top.mpr fin)).ne
  have shell : (O \ closure A).Nonempty := by
    by_contra h
    have eq : O = closure A := Subset.antisymm
      (fun x hx => by_contra fun hn => h ⟨x,hx,hn⟩) nest
    have cl : IsClosed O := eq.symm ▸ isClosed_closure
    exact (isClopen_iff.mp ⟨cl,oo⟩).elim (ne.mono sub).ne_empty proper
  have sp : 0 < volume (O \ A) :=
    ((oo.sdiff isClosed_closure).measure_pos volume shell).trans_le
      (measure_mono (sdiff_subset_sdiff Subset.rfl subset_closure))
  have b : 0 < volume.real (O \ A) :=
    ENNReal.toReal_pos sp.ne' ((measure_mono sdiff_subset).trans_lt (lt_top_iff_ne_top.mpr fin)).ne
  have e := measureReal_sdiff (μ := volume) sub oa.measurableSet fin
  rw [e] at b
  have p := a.trans (sub_pos.mp b)
  let g : Geometry := ⟨_,_,p,div_pos a p,(div_lt_one p).mpr (sub_pos.mp b)⟩
  have m : g.V * g.θ = volume.real A := mul_div_cancel₀ _ p.ne'
  refine ⟨g,rfl,rfl,?_,?_⟩
  · rw [Geometry.core,min_eq_right g.outer.le,mul_assoc,m]
  · rw [Geometry.shell,max_eq_left (sub_nonneg.mpr g.outer.le),mul_assoc,mul_sub,mul_one,m,e]

end PlasmaLean.Circular.Construction.Flow.Persist.Burn.Operating

namespace PlasmaLean.Circular.Construction.Flow.Persist

open Set Fields MeasureTheory Burn.Operating Forms PhaseData
open CoilControl CoilControl.SmoothBoundary

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A B D E : AnglePoint → Space}
    (v : TraceVacuum l j A B D E)

/-- Integrating a step profile counts the two measured volumes without overlap. -/
theorem TraceVacuum.step_integral (p q : ℝ) :
    (∫ x, v.pressure p q x) =
      volume.real (core v.R v.z) * p + volume.real (core v.S v.w \ core v.R v.z) * q := by
  have e : v.pressure p q =
      fun x => (core v.R v.z).indicator (fun _ => p) x +
        (core v.S v.w \ core v.R v.z).indicator (fun _ => q) x := by
    funext x
    by_cases hi : x ∈ core v.R v.z
    · simp [TraceVacuum.pressure,hi]
    by_cases ho : x ∈ core v.S v.w <;> simp [TraceVacuum.pressure,hi,ho]
  have mi := v.dom.oi.measurableSet
  have ms := v.dom.oo.measurableSet.diff mi
  have ii : IntegrableOn (fun _ => p) (core v.R v.z) volume :=
    integrableOn_const ((measure_mono subset_closure).trans_lt v.dom.ci.measure_lt_top).ne
  have is : IntegrableOn (fun _ => q) (core v.S v.w \ core v.R v.z) volume :=
    integrableOn_const
      ((measure_mono (sdiff_subset.trans subset_closure)).trans_lt v.dom.co.measure_lt_top).ne
  rw [e,integral_add (ii.integrable_indicator mi) (is.integrable_indicator ms),
    integral_indicator mi,integral_indicator ms,setIntegral_const,setIntegral_const]
  simp

/-- The two nominal histories give exactly these pressures in SI units. -/
theorem TraceVacuum.burn_pressure (a b : Layer) (t : ℝ) :
    v.pressure (a.pascal (10^20) t) (b.pascal (9*10^19) t) =
      v.pressure 480652.9902 432587.69118 := by
  rw [Layer.pascal_eq,Layer.pascal_eq]
  norm_num [Fusion.keV]

theorem TraceVacuum.pressure_integral {g : Geometry}
    (h : g.Matches (core v.R v.z) (core v.S v.w)) :
    (∫ x, v.pressure 480652.9902 432587.69118 x) = 30 * Fusion.keV * g.count 1 := by
  rw [v.step_integral,Geometry.count,h.innerCount,h.shellCount]
  unfold Fusion.keV
  ring

end PlasmaLean.Circular.Construction.Flow.Persist
