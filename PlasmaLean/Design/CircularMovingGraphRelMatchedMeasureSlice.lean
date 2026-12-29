/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasurePass

/-! # Per-time kinetic comparison for the limiting pulse -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight.Species Rel.Mild Kernel
open Mild.Pulse Mild.Pulse.Discrepancy.Exterior Mild.Pulse.Exterior
open Mollifier
open scoped Classical
namespace Resolved
variable {τ β c e w Λ Rₘ C K D J₀ r ε L T : ℝ}
  {v : Device τ β} {u : Traces v} {J : Gaps u}
  {x : Zone v.a c 1} {y : Zone v.a c 0.9} {S : Ray.MatrixField}
  {a : Profile J x e w Λ Rₘ C K D S}
  {b z : Space} {Y : Pulse.Exterior.Profile}
open Rel.Kernel.Local.Reaction
open Rel.Transfer.Sensors (shift)
open Flight MaxwellGroup RelJump
variable {P : Rel.Kernel.Local.Reaction.Parameters} {s : Rel.Transfer.Sensors}
  {P₀ R N Q A B δ : ℝ} {k : MaxwellGroup.Kernel}
  {pw : 0 < w} {pl : 0 < Λ} {p : 0 ≤ T}
  {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
  {V : ℝ → Cell}


variable (g : Benchmark v s P T L e Y V) (a : Profile J x e w Λ Rₘ C K D S)
variable (m : Solution v pw pl e T p P P₀ R N Q L s rate a.data.total T)
open Average (Spacetime)
open Pulse.Discrepancy
open LaunchCap


theorem strict_prefixes {T : ℝ} (p : 0 < T) {P : ℝ → Prop}
    (h : ∀ A ∈ Ico (0:ℝ) T, ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) A), P t) :
    ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) T), P t := by
  let f := fun n : ℕ => max 0 (T-1/(n+1:ℝ))
  have l (n : ℕ) : f n < T := max_lt p (sub_lt_self _ (by positivity))
  have j : Ioo (0:ℝ) T = ⋃ n : ℕ, Ioo (0:ℝ) (f n) := by
    apply Subset.antisymm
    · intro t ht
      obtain ⟨n,d⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
        (gt_mem_nhds (sub_pos.mpr ht.2))).exists
      exact mem_iUnion.mpr ⟨n,ht.1,(lt_sub_comm.mp d).trans_le (le_max_right _ _)⟩
    exact iUnion_subset fun n => Ioo_subset_Ioo_right (l n).le
  rw [j,ae_restrict_iUnion_iff]
  exact fun n => h _ ⟨le_max_left _ _,l n⟩

theorem Benchmark.phase (pr : 0 ≤ r) (size : r+T < J₀)
    (off : Clear v w Λ (J₀+1) b) {U : ℝ}
    (initial : phaseDistance 0 b J₀ a.data.total Y 0 ≤ U) :
    ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) T), ∀ i,
      (∫ x in ball b r, discrepancy a m Y i t x) ≤ g.factor * U := by
  apply strict_prefixes m.positive
  intro A h
  have n : 0 ≤ phaseDistance 0 b J₀ a.data.total Y 0 := integral_nonneg fun _ => sq_nonneg _
  obtain ⟨Z,k,d⟩ := g.approximations a m h.1 h.2 pr size (by simpa using off) initial
  exact ae_all_iff.mpr fun i =>
    g.pass_phase a m h.1 h.2 k (mul_nonneg g.factor_pos.le (n.trans initial)) d i

theorem Benchmark.phase_bulk (pr : 0 ≤ r) (d : 0 < D) (size : r+T < J₀)
    (off : Clear v w Λ (J₀+1) b)
    (e₀ : value Y 0 = distribution x (LaunchStress.step v (Λ⁻¹ • b))) :
    ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) T), ∀ i,
      (∫ x in ball b r, discrepancy a m Y i t x) ≤
        g.factor * (cost x Rₘ J₀ * (D * (w/Λ))^2) := by
  exact g.phase a m pr size off (a.initial_bound pw pl d (by linarith [m.positive])
    (by simpa using off.mono (le_add_of_nonneg_right zero_le_one)) (by simpa using e₀))

end Resolved

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
