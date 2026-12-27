/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgeRemovePlain

/-! # Ballistic and charged slots in the comparison weight -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric
open scoped ENNReal ContDiff

open Planar Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open scoped NNReal RealInnerProductSpace Convolution

namespace Wedge.Remove

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {r : Realization T e M P D Z L d par angle H l r₀}
    {i : Fin 6} {α R ε h B : ℝ} {K : Set Space}
    {ψ : ℝ × Space → ℝ}


def radialWeight (ε : ℝ) (z : Domain) := w ε ‖z.2.2‖

theorem radialWeight_smooth (a : 0 < ε) : ContDiff ℝ ∞ (radialWeight ε) := by
  have d : ContDiff ℝ ∞ (fun z : Domain => ε^2 + ‖proj z‖^2) :=
    contDiff_const.add (proj.contDiff.norm_sq ℝ)
  exact d.inv fun z => by dsimp; positivity

theorem Outer.radialWeight_mul {ψ : Domain → ℝ} (o : Outer ψ) (a : 0 < ε) :
    Outer (ψ * radialWeight ε) := by
  refine ⟨o.smooth.mul (radialWeight_smooth a),o.compact.mul_right,?_⟩
  intro z y v
  change sliceP ψ z y * w ε ‖y‖ = ψ z * w ε ‖z.2.2‖
  rw [o.radial z y v,v]

/-- The neutral slot takes the exact radial weight, with no positive
collision frequency or artificial collision rate. -/
inductive Profile (r : Realization T e M P D Z L d par angle H l r₀)
    (i : Fin 6) (R : ℝ) where
  | charged (α : ℝ) (s : Setup r i α R)
  | neutral (q : charges e i = 0)

namespace Profile

theorem exists_all (r : Realization T e M P D Z L d par angle H l r₀)
    (R : ℝ) (law : ∀ i, charges e i ≠ 0 →
      ∃ α : ℝ, 0 < α ∧ ∀ t, 0 < t → angle i t = α/t^3) :
    Nonempty (∀ i, Profile r i R) := by
  have y (i : Fin 6) : Nonempty (Profile r i R) := by
    by_cases q : charges e i = 0
    · exact ⟨.neutral q⟩
    obtain ⟨α,p,j⟩ := law i q
    obtain ⟨s⟩ := Wedge.make r i p j R
    exact ⟨.charged α s⟩
  exact ⟨fun i => Classical.choice (y i)⟩

def weight (v : Profile r i R) (ε h : ℝ) : Domain → ℝ :=
  match v with
  | .charged _ s => lift s ε h
  | .neutral _ => radialWeight ε

variable (v : Profile r i R)

theorem smooth (a : 0 < ε) (n : 0 < h) (z : Domain) (u : z.2.2 ≠ 0) :
    ContDiffAt ℝ ∞ (v.weight ε h) z := by
  cases v with
  | charged _ s => exact lift_smooth s ε n z u
  | neutral _ => exact (radialWeight_smooth a).contDiffAt

theorem sandwich (ε : ℝ) (n : 0 ≤ h) (q : h ≤ 1) (z : Domain) :
    3/4*w ε ‖z.2.2‖ ≤ v.weight ε h z ∧ v.weight ε h z ≤ 5/4*w ε ‖z.2.2‖ := by
  cases v with
  | charged _ s => exact s.sandwich ε n q (z.1,z.2.1 2) z.2.2
  | neutral _ =>
    change 3/4*w ε ‖z.2.2‖ ≤ w ε ‖z.2.2‖ ∧ w ε ‖z.2.2‖ ≤ 5/4*w ε ‖z.2.2‖
    have j : 0 ≤ w ε ‖z.2.2‖ := Compensated.wp _ _
    constructor <;> linarith

theorem data {m g j ψ : Domain → ℝ}
    (f : Coefficients T K R m g j) (o : Outer ψ)
    (a : 0 < ε) (b : ε ≤ 1) (p : 0 < h) (q : h ≤ ε) (k : IsCompact K) :
    Data T K (planar r i) (diffusive (angle i)) m g j (ψ * v.weight ε h) := by
  cases v with
  | charged _ s => exact f.weighted_data s o a b p q k
  | neutral _ => exact f.any_data r i (o.radialWeight_mul a) k

theorem weighted_limit {m g j : Domain → ℝ}
    (f : Coefficients T K R m g j)
    (l : 0 < B) (u : R ≤ B) (c : ContDiff ℝ ∞ ψ) (s : HasCompactSupport ψ)
    (a : 0 < ε) (b : ε ≤ 1) (p : 0 < h) (q : h ≤ ε) (k : IsCompact K) :
    Integrable (reduced (planar r i) (angle i) m g j ψ (v.weight ε h)) (region T K) ∧
    Tendsto (fun ρ => iterated T K (stage (planar r i) (diffusive (angle i)) m g j
      (mask ρ (outer B ψ * v.weight ε h)))) (𝓝[>] 0)
        (𝓝 (iterated T K (reduced (planar r i) (angle i) m g j ψ (v.weight ε h)))) := by
  apply recover l c s _ (f.zero u) (v.data f (outer_test l c s) a b p q k)
  exact (ae_momentum T K).mono fun z y => (v.smooth a p z y).differentiableAt (by simp)

end Profile

end Wedge.Remove
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
