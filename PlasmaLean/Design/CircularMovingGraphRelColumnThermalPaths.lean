/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnThermal

/-! # Electron and retained helium paths -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace ContDiff

open Metric MaxwellGroup Flight Flight.Species
open scoped NNReal
open Rel.Kernel Rel.Kernel.Local

namespace Column
open PlasmaLean.Circular.Construction.Flow.Persist.Burn

variable {a : Preparation} {c N t : ℝ} (z : Zone a c N)

def slowDensity (t : ℝ) (x : Space) :=
  thermalTime t * primitive z.control.ash z.control.transfer t * a.p.ash.density x

theorem slow_eq (h : t ∈ Icc 0 10) (x : Space) :
    slowDensity z t x = z.control.ash t * a.p.ash.density x := by
  rw [slowDensity,(thermalTime_one h).eq_of_nhds,one_mul,
    primitive_eq (transfer_cont z.control) (fun _ h => z.control.dash h) h]

def slowPath : PacketPath 10 z.slow where
  f := slowDensity z
  smooth := ((thermalTime_smooth.comp contDiff_fst).mul
    ((primitive_smooth (transfer_cont z.control)).comp contDiff_fst)).mul
      ((a.p.ash.window.smooth.of_le (by simp)).comp contDiff_snd)
  compact := by
    apply HasCompactSupport.intro (thermalTime_compact.prod a.p.ash.window.compact)
    rintro ⟨t,x⟩ h
    change thermalTime t * _ * a.p.ash.density x = 0
    by_contra n
    exact h ⟨subset_tsupport _ (left_ne_zero_of_mul (left_ne_zero_of_mul n)),
      subset_tsupport _ (right_ne_zero_of_mul n)⟩
  radial t x y h := by rw [slowDensity,slowDensity,a.p.ash.window.radial _ _ h]
  nonneg t h x := by
    rw [slow_eq z h]
    exact mul_nonneg (sub_nonneg.mpr (z.s.counts h).2.1) (a.p.ash.window.nonneg _)
  eval t h g m := by
    have pos : 0 ≤ z.control.ash t := sub_nonneg.mpr (z.s.counts h).2.1
    simp_rw [slow_eq z h,mul_assoc,integral_const_mul,Zone.slow,integral_smul_measure,
      ENNReal.toReal_ofReal pos,smul_eq_mul]
    exact congrArg (z.control.ash t * ·) ((Species.Packet.electron a.p.ash).eval g m)

def electronDensity (t : ℝ) (x : Space) :=
  thermalTime t * mix (primitive z.control.u z.control.G t) (a.p.low.density x) (a.p.high.density x)

theorem electron_eq (h : t ∈ Icc 0 10) (x : Space) :
    electronDensity z t x = (z.control.profile h).density x := by
  rw [electronDensity,(thermalTime_one h).eq_of_nhds,one_mul,
    primitive_eq (G_cont z.control) (fun _ h => z.control.du h) h]
  rfl

def electronPath : PacketPath 10 z.electronFlow where
  f := electronDensity z
  smooth := by
    have u := primitive_smooth (f:=z.control.u) (G_cont z.control)
    have k := thermalTime_smooth
    have l := a.p.low.window.smooth.of_le (by simp : (1:ℕ∞ω) ≤ ∞)
    have r := a.p.high.window.smooth.of_le (by simp : (1:ℕ∞ω) ≤ ∞)
    unfold Function.uncurry electronDensity mix
    fun_prop
  compact := by
    apply HasCompactSupport.intro
      (thermalTime_compact.prod (a.p.low.window.compact.union a.p.high.window.compact))
    rintro ⟨t,x⟩ h
    change thermalTime t * mix _ (a.p.low.density x) (a.p.high.density x) = 0
    by_cases m : t ∈ tsupport thermalTime
    · have n : x ∉ tsupport a.p.low.density ∪ tsupport a.p.high.density :=
        fun hx => h ⟨m,hx⟩
      simp [mix,image_eq_zero_of_notMem_tsupport (not_or.mp n).1,
        image_eq_zero_of_notMem_tsupport (not_or.mp n).2]
    rw [image_eq_zero_of_notMem_tsupport m,zero_mul]
  radial t x y h := by
    rw [electronDensity,electronDensity,a.p.low.window.radial _ _ h,a.p.high.window.radial _ _ h]
  nonneg t h x := by rw [electron_eq z h]; exact (z.control.profile h).window.nonneg x
  eval t h g m := by
    simp_rw [electron_eq z h,z.electronFlow_eq h]
    exact (Species.Packet.electron (z.control.profile h)).eval g m

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
