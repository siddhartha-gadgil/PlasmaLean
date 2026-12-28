/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupMantle
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilitySupDetectors

/-! # All detector shapes at once -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} {M P' : ℝ} {I O : Set Space}
    {s : Sensors} {Λ : ℝ} {b : Space}
    {Y : Pulse.Exterior.Profile} {V' : ℝ → Cell}
    {u : ℝ → Space → Cell}

open Pulse SheetRun


namespace Stability

variable {d : CompleteRun v H x y e T p P P₀ R N Q L s rate Λ tol}

variable {pt : (0:ℝ) ≤ 10}
    {r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol}
    {d J : ℝ}

open Cuts PhaseData Contract Rel.Transfer
variable {B : Set Space} {ε D F : ℝ} {σ : SI.System (Dilation.back (SI.light*Λ) ⁻¹' W)}
    {q : Survey v W B d D Λ} {electric : ℝ → ℝ → ℝ} {l' : PulseHistory 10}
    {t δ : ℝ}


/-- There is no regularity or perimeter requirement on the detector.
In the occupied zones the surface error comes entirely from the two
fixed physical sheets. The exterior has its exact volume cost. -/
theorem any_detector {C₀ : ℝ} (bd : LaunchCap.Bounds v H C₀)
    (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (ch : Continuous H) (cfg : Settings s P P.A P₀ L c)
    (shared : Mild.Column.Shared x y P.A P₀) (pl : Q ≤ L)
    (h : ∀ i, Measurable (rate i)) (sg : Sample.Singular L rate)
    (hn : 0 ≤ N) (e : ℝ) {g : ℝ} (pg : 0 < g) :

    ∃ σ M : ℝ, 0 < σ ∧ ∀ᶠ Λ : ℝ in atTop, ∀ {R tol : ℝ} {pt : (0:ℝ) ≤ 10}
      (r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol)
      {u : ℝ → Space → Cell}, Traced r u → tol ∈ Icc 0 σ →
      ∀ t ∈ Retain.I, ∀ {Z : Set Space}, MeasurableSet Z → Bornology.IsBounded Z →
        IntegrableOn (gap v Λ x y u t) Z →
        (∫ z in Z, gap v Λ x y u t z) ≤ g*volume.real Z + M*(SI.light*Λ)^2 +
          volume.real (Z \ scaledOuter v (SI.light*Λ)) := by
  obtain ⟨K,_,cost⟩ := sheets_cost v
  obtain ⟨σ₁,p₁,a⟩ := center_control bd wall ch cfg shared pl h sg hn e pg
  obtain ⟨σ₂,p₂,b⟩ := mantle_control bd wall ch cfg shared pl h sg hn e pg
  let C := Species.μ.real (allSlots L)*(P.A+10*N)
  have pp := P.hA
  have pc : 0 ≤ C := by unfold C; positivity
  refine ⟨min σ₁ σ₂,C*K,lt_min p₁ p₂,?_⟩
  filter_upwards [a,b,eventually_ge_atTop 15] with Λ a b p R tol pt r u tr hi t ht Z m f i
  have po : 0 < Λ := by linarith
  have o : MeasurableSet (scaledOuter v (SI.light*Λ)) :=
    v.dom.oo.measurableSet.preimage (by unfold Dilation.back; fun_prop)
  obtain ⟨fin,d⟩ := cost p
  have k := (measureReal_mono (inter_subset_right (s:=Z)) fin).trans d
  refine le_trans ?_ (add_le_add_left (add_le_add_right
    ((mul_le_mul_of_nonneg_left k pc).trans_eq (mul_assoc C K _).symm) _) _)
  refine detector m f.measure_lt_top.ne o sheets_meas i pg.le pc
    (fun z => (gap_values z).2.2) (gap_ceiling tr cfg shared hn ht) ?_
  refine sweep_cover (f.subset (sdiff_subset.trans inter_subset_left)) ?_
  intro z hz
  let w := Dilation.back SI.light z
  have out : w ∈ scaledOuter v Λ := by
    unfold w scaledOuter
    rw [← mem_preimage,CompleteRun.scale_preimage]
    exact hz.1.2
  have d : w ∉ cthickening 13 (frontier (scaledInner v Λ)) :=
    fun l => hz.2 (Or.inl (cthickening_mono (by norm_num : (13:ℝ) ≤ 14) _ l))
  have e : w ∉ cthickening 13 (frontier (scaledOuter v Λ)) :=
    fun l => hz.2 (Or.inr (cthickening_mono (by norm_num : (13:ℝ) ≤ 14) _ l))
  have eq : z = SI.light • w := (smul_inv_smul₀ Spatial.light_pos.ne' z).symm
  rw [eq]
  by_cases j : w ∈ scaledInner v Λ
  · exact a r tr po ⟨hi.1,hi.2.trans (min_le_left ..)⟩ j d e t ht
  exact b r tr po ⟨hi.1,hi.2.trans (min_le_right ..)⟩ out j d e t ht

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
