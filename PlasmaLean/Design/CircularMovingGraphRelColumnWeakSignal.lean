/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWeakDisk
public import PlasmaLean.Design.CircularMovingGraphRelColumnBand
public import PlasmaLean.Design.CircularMovingGraphRelColumnBounds

/-! # Pointwise identification of disk samples of the projected source -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal


open scoped Interval


open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open Cone
open scoped RealInnerProductSpace

def read (j : Fin 3) := (EuclideanSpace.proj j : Space →L[ℝ] ℝ).comp readE

variable {m q : Fin 6 → ℝ} {pm : ∀ i, 0 < m i} {s Z : ℝ}
variable {T ρ M N P R δ W h b : ℝ}
    {G : ℝ → Cell → Cell} {a : Source q T ρ M N P G}
    {rate : Fin 6 → ℝ → ℝ} {hr : ∀ i, Measurable (rate i)}
    {p : 0 ≤ T} {k : MaxwellGroup.Kernel} {D : Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}


variable (sl : Slab axis T b W x₀ u₀ D) (unit : k.UnitAt h) (small : h ≤ 1) (pd : 0 < δ)
    (r : Model m q pm k p D axis W (ρ+δ⁻¹) M N P R (a.gain hr δ) x₀ u₀ u f)

include sl unit small pd r

theorem Slab.signal_disk (hs : s ∈ Icc 0 T) (pz : 0 ≤ Z) (large : Z+10+2*T ≤ b)
    (off : ∀ᵐ z ∂ν, z.1 ∉ band axis R Z → x₀ z = 0)
    (x : Space) (d : ‖lateral x‖ ≤ 1) (j : Fin 3) :
    r.signal (s,x 2) j = ∫ y, four k (y-x) * read j (current m q pm (f s) y) := by
  let C := current m q pm (f s)
  have v : vanishes C (Z+1+s) := (r.normal pd off pz axis_norm hs).2
  have a := four_bump unit
  by_cases l : |x 2| ≤ b-2
  · let u := stack (lateral x) 0
    have e : x = x 2 • axis + u := by
      change x = x 2 • axis + stack (lateral x) 0
      conv => lhs; rw [← stack_lateral x]
      ext i
      fin_cases i <;> simp [axis,coord,stack_axis] <;> rfl
    rw [sl.signal_integral unit small pd r hs (by linarith)]
    change read j (∫ y, four k (y - x 2 • axis) • C y) = _
    obtain ⟨L,w⟩ := a.compact.exists_bound_of_continuous a.regular.continuous
    have i : Integrable (fun y => four k (y - x 2 • axis) • C y) :=
      (L1.integrable_coeFn C).bdd_smul L
        (a.regular.continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
        (ae_of_all _ fun _ => w _)
    rw [← (read j).integral_comp_comm i,← integral_add_right_eq_self
      (fun y => four k (y-x) * read j (C y)) u]
    have n : ‖u‖ ≤ 2*(b+1) := by rw [show u = _ from rfl,flat_norm];linarith [sl.radius]
    apply integral_congr_ae
    filter_upwards [(sl.transverse unit small pd r u (flat_perp _) n hs).2] with y r'
    rw [map_smul,smul_eq_mul,show y+u-x = y-x 2 • axis by
      calc y+u-x = y+u-(x 2 • axis+u) := congrArg (fun v => y+u-v) e
           _ = _ := by abel]
    by_cases z : four k (y-x 2 • axis) = 0
    · rw [z,zero_mul,zero_mul]
    rw [r' (mem_closedBall_zero_iff.mpr (by
      have w := norm_le_norm_sub_add y (x 2 • axis)
      rw [norm_smul,axis_norm,mul_one,Real.norm_eq_abs] at w
      linarith [a.support _ z]))]
  rw [r.signal_off unit v (by linarith [hs.2]),integral_eq_zero_of_ae]
  · rfl
  filter_upwards [v] with y hy
  change four k (y-x) * read j (C y) = 0
  by_cases z : four k (y-x) = 0
  · rw [z,zero_mul]
  have e : ⟪x,axis⟫ = x 2 := by simp [axis,coord,PiLp.inner_apply]
  rw [hy (farther (h:=4*h+1) (by rw [e];linarith [hs.2])
    (by rw [norm_sub_rev];linarith [a.support _ z])),map_zero,mul_zero]

end Column
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
