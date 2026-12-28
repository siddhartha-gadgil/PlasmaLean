/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelOperationReference
public import PlasmaLean.Design.CircularMovingGraphRelOperationUniform

/-! # Transfer of untouched distributions to the SI operating tests -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Operation

open Fields MeasureTheory Set Filter Topology Metric
open Flight Flight.Species Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open Planar.Kinetic GraphMetric.Cuts
open scoped NNReal ENNReal RealInnerProductSpace ContDiff

open Column Rel.Kernel

variable {W A O : Set Space} {s : SI.System W} {u : ℝ → Space → Cell}
    {a : Preparation} {c N t R : ℝ} {P : Parameters} {x : Space}
    {z : Zone a c 1} {w : Zone a c 0.9}
    (d : Spatial.Thermal s a.p P u)

include d

theorem exterior (e : restore u t x = 0) : s.Exterior (powers a.p P u) t x := by
  refine ⟨vacant d e,?_,?_⟩ <;> simp [powers,power,e,events,deposit,vacuum]

variable (hc : P.c = c) (hq : P.q = 0.01)
include hc hq

theorem interior {v : Zone a c N} (h : t ∈ Icc (0:ℝ) 10)
    (e : restore u t x = (inventory v).cell t) :
    s.Interior (powers a.p P u) v h x := by
  refine ⟨fixed d h e,?_,?_⟩
  · simp only [powers,e,reference_events (inventory v) hc hq h,Zone.output,
      Fusion.fusionEnergy]
    ring
  simp only [powers,power,e,reference_alpha (inventory v) h]
  ring

theorem locality (l : Local (restore u) z w A O R) :
    s.Locality (powers a.p P u) z w A O R := by
  refine ⟨?_,?_,?_⟩
  · filter_upwards [l.initial] with x h
    have t : (0:ℝ) ∈ Icc 0 10 := by simp
    exact ⟨fun m => fixed d t (h.first m),fun m n => fixed d t (h.second m n),
      fun m => vacant d (h.outside m)⟩
  · intro t ht
    filter_upwards [l.exterior t ht] with x h m
    exact vacant d (h m)
  intro t ht
  filter_upwards [l.clear t ht] with x h i j
  have e := h i j
  exact ⟨fun m => interior d hc hq ht (e.first m),
    fun m n => interior d hc hq ht (e.second m n),fun m => exterior d (e.outside m)⟩

open GraphMetric

theorem physical_locality (l : Local u z w A O R) :
    s.Locality (powers a.p P u) z w (Dilation.back SI.light ⁻¹' A)
      (Dilation.back SI.light ⁻¹' O) (SI.light*R) :=
  locality d hc hq l.si

/-- All the operating-test inputs on this tuple of densities, fields and
powers. Gauss's law is taken for the exact all-charged observation. -/
theorem valid {M L D e N K ε : ℝ} (a₀ : Cells P M L u)
    (hr : ∀ i, (s.u i).R = D)
    (hm : ∀ i, (s.u i).M = 10^20 * Spatial.ceiling M N K e i.castSucc.castSucc)
    (l : Local u z w A O R)
    (g : Gauss W 10 ε (input s a.p P u).state.charge s.E) :
    (input s a.p P u).Valid z w (Dilation.back SI.light ⁻¹' A)
      (Dilation.back SI.light ⁻¹' O) (SI.light*R) (ceiling P M N K e D) ε :=
  ⟨g,sources d a₀,uniform a.p a₀ hr hm,physical_locality d hc hq l⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Operation
