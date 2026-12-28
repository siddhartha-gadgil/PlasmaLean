/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakZoneCover

/-! # One kinetic parameter set before the reaction and zone choices -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift growth reach)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}


open Pulse
variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₀ C₁ : ℝ}


namespace Stability.Peak


open Rel.Kernel.Local.Reaction (commonParameters common_net)

theorem shared_box (a : Rel.Kernel.Preparation) :
    ∃ M > 0, ∃ R : ℝ, ∀ {c : ℝ} (x : Rel.Kernel.Zone a c 1) (y : Rel.Kernel.Zone a c 0.9),
    Mild.Column.Shared x y M R := by
  obtain ⟨A,pa,R,pr,h⟩ := base_box a
  obtain ⟨n,hn,g⟩ := common_net pa.le
  let P := commonParameters (show (52000:ℝ) ∈ Icc (52000:ℝ) 52002 by constructor <;> norm_num) pa.le
  have p : 0 < A + 10 * (n + growth a.p P) :=
    add_pos_of_pos_of_nonneg pa (mul_nonneg (by norm_num)
      (add_nonneg hn (Sensors.growth_nonneg a.p P)))
  exact ⟨_,p,R,fun x y => ⟨p,pr,(Mild.Column.inventory x).uniform_cover
    (h x) g hn pr,(Mild.Column.inventory y).uniform_cover (h y) g hn pr⟩⟩

/-- The numerical parameters are common across all reaction constants
and both zones. Only the argument c of the kinetic kernel varies. -/
theorem zone_preset (a : Rel.Kernel.Preparation) :
    ∃ A : ℝ, ∃ pa : 0 < A, ∃ P₀ N : ℝ, 0 < P₀ ∧ 0 ≤ N ∧
      ∀ {c : ℝ} (x : Rel.Kernel.Zone a c 1) (y : Rel.Kernel.Zone a c 0.9),
        Preset x y (commonParameters x.fit pa.le) P₀ N P₀ := by
  obtain ⟨M,pm,P₀,h⟩ := shared_box a
  have pa : 0 < 2*M := by positivity
  obtain ⟨n,hn,g⟩ := common_net pa.le
  have h₀ : (52000:ℝ) ∈ Icc (52000:ℝ) 52002 := by constructor <;> norm_num
  let V := commonParameters h₀ pa.le
  let N := n + growth a.p V
  have nn : 0 ≤ N := add_nonneg hn (Sensors.growth_nonneg a.p V)
  obtain ⟨x₀⟩ := a.zone h₀ (N:=1) (by constructor <;> norm_num)
  obtain ⟨y₀⟩ := a.zone h₀ (N:=0.9) (by constructor <;> norm_num)
  have pp : 0 < P₀ := (show (0:ℝ) < 215000 by norm_num).trans_le
    ((le_max_left ..).trans (h x₀ y₀).reach)
  refine ⟨_,pa,P₀,N,pp,nn,?_⟩
  intro c x y
  let P := commonParameters x.fit pa.le
  have hp : 0 < P.A := pa
  have half : P.A/2 = M := by change 2*M/2 = M; ring
  refine ⟨?_,rfl,rfl,nn,le_rfl,?_⟩
  · change Mild.Column.Shared x y (P.A/2) P₀
    rw [half]
    exact h x y
  intro e F hF d
  let s := Sensors.radial (P.A+10*N) d F hF
  obtain ⟨_,_,⟨i⟩⟩ := reaction_term P (s.theta a.p) e
  let i' : SourceTerm (charges e) P.loss n 215000 (reaction P (s.theta a.p)) := {
    i with
    growth := hn
    box := fun t _ _ hu => g.shifted_box hn x.fit (Or.inl rfl) (s.theta a.p) le_rfl t hu
    reach := fun t r hr u hu => Rel.Kernel.Local.Reaction.shifted_radius P u
      (Or.inl rfl) (s.theta a.p) P.loss t r hr hu }
  exact ⟨(i'.add (s.term a.p P e)).source hp 10 (h x y).reach⟩

end Stability.Peak
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
