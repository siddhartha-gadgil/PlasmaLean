/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnBump

/-! # The coupled signal as a phase moment along the translated test -/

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
open scoped RealInnerProductSpace ContDiff

variable {m q : Fin 6 → ℝ} {pm : ∀ i, 0 < m i} {s σ t x : ℝ} {j : Fin 3}

theorem read_velocity (m q : Fin 6 → ℝ) (y : Species.Momentum) :
    readE (Species.weight m q y) = q y.1 • Average.V (m y.1) y.2 := by
  rw [Species.weight,map_smul]
  congr 1
  ext i
  fin_cases i <;> simp [readE,Species.electric]

theorem line_pair (m q : Fin 6 → ℝ) (pm : ∀ i, 0 < m i) (f : Total)
    {χ : Space → ℝ} (c : Continuous χ) (d : HasCompactSupport χ)
    (x s t σ : ℝ) (j : Fin 3) :
    readE (∫ y, χ (y-(x-σ*(t-s)) • axis) • current m q pm f y) j =
      Pulse.moment (lineW m q σ j t (slideχ χ (-x))) s f := by
  let b := (x-σ*(t-s)) • axis
  obtain ⟨C,h⟩ := d.exists_bound_of_continuous c
  let g := (EuclideanSpace.proj (𝕜:=ℝ) j).comp readE
  let w := fun z : Phase => χ (z.1-b) • Species.weighted m q f z
  have i : Integrable w ν := (weighted_int m q pm f).bdd_smul C
    (c.comp (continuous_fst.sub continuous_const)).aestronglyMeasurable (ae_of_all _ fun _ => h _)
  have l : (∫ y, χ (y-b) • current m q pm f y) = ∫ z, w z ∂ν := by
    rw [integral_prod _ i]
    apply integral_congr_ae
    filter_upwards [current_eq m q pm f] with y e
    rw [e]
    exact (integral_smul _ _).symm
  change g (∫ y, χ (y-b) • current m q pm f y) = _
  rw [l,← g.integral_comp_comm i,Pulse.moment]
  apply integral_congr_ae
  filter_upwards with z
  simp only [g,ContinuousLinearMap.comp_apply,w,Species.weighted,map_smul,
    read_velocity,Pulse.eval,lineW,slideχ]
  change χ _ * (f z * (q z.2.1 * Average.V (m z.2.1) z.2.2 j)) = _
  rw [show z.1-b = z.1 - (σ*(s-t)) • axis + (-x) • axis by
    unfold b
    rw [show x-σ*(t-s) = σ*(s-t)+x by ring,add_smul,neg_smul]
    abel]
  ring


variable {T ρ M N P R δ W h b : ℝ}
    {G : ℝ → Cell → Cell} {a : Source q T ρ M N P G}
    {rate : Fin 6 → ℝ → ℝ} {hr : ∀ i, Measurable (rate i)}
    {p : 0 ≤ T} {k : MaxwellGroup.Kernel} {D : Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}


variable (sl : Slab axis T b W x₀ u₀ D) (unit : k.UnitAt h) (small : h ≤ 1) (pd : 0 < δ)
    (r : Model m q pm k p D axis W (ρ+δ⁻¹) M N P R (a.gain hr δ) x₀ u₀ u f)

include sl unit small pd r

open MaxwellGroup.Kernel

theorem Slab.signal_integral (hs : s ∈ Icc 0 T) (d : |x|+1 ≤ b) :
    r.signal (s,x) = readE (∫ y, four k (y-x • axis) • current m q pm (f s) y) := by
  rw [r.signal_eq,← four_average]
  have v := sl.local_drive unit small pd r hs
  dsimp only at v
  congr 1
  apply average_eq (R := b-1) _ unit small
  · rw [mem_closedBall_zero_iff,norm_smul,axis_norm,mul_one,Real.norm_eq_abs]
    linarith
  rw [sub_add_cancel]
  generalize k.source (project k axis W (current m q pm (f s))) = V at v ⊢
  generalize k.blend (k.blend (k.source (current m q pm (f s)))) = U at v ⊢
  filter_upwards [local_id 0 b V,local_id 0 b U] with y i j z
  rw [i z,j z,v]

theorem Slab.signal_ray (hs : s ∈ Icc 0 T) (d : |x-σ*(t-s)|+1 ≤ b) (j : Fin 3) :
    r.signal (s,x-σ*(t-s)) j =
      Pulse.moment (lineW m q σ j t (slideχ (four k) (-x))) s (f s) := by
  rw [sl.signal_integral unit small pd r hs d]
  exact line_pair m q pm _ (four_bump unit).regular.continuous (four_bump unit).compact x s t σ j

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
