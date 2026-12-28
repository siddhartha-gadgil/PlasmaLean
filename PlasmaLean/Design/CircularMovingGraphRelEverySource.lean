/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelEveryBuild

public import PlasmaLean.Design.CircularMovingGraphRelColumnTensorLimit

/-! # Reaction and angular terms on the entire closed interval -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal RealInnerProductSpace ContDiff

namespace Every

variable {b : Calibrated} {P : Parameters} {m q : Fin 6 → ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S L R M : ℝ} {g : Fin 6 → Spacetime → Space → ℝ} {x₀ : Total}
    {U : MaxwellGroup.State} {H : Space → Space} {J : ℝ → MaxwellGroup.State}

open Sample
variable {φ : Weight} (w : WholePulse b P m q rate S L R M g x₀ U H J)

def sensors (p : 0 ≤ M) (L : ℝ) :=
  Sensors.radial M p (max L (Collision.A+7000)) (le_max_right _ _)

include w

theorem stationary (pm : 0 ≤ M) :
    RegionalLimit (volume.restrict (slab S)) P (sensors pm L) L
      (fun _ => cellsOf L g) (cellsOf L g) := by
  refine ⟨fun _ => w.density,w.density,?_⟩
  filter_upwards [w.bounds] with x hx
  exact CellLimit.radial pm _ (fun _ => ⟨hx.1,hx.2.1,hx.2.2⟩)
    ⟨hx.1,hx.2.1,hx.2.2⟩ (fun _ _ _ => tendsto_const_nhds)

theorem reaction (pm : 0 ≤ M) (a : Test φ) :
    IntegrableOn (unrestricted b P L g φ) (Ioc 0 S) := by
  obtain ⟨_,k,j⟩ := region_bounds a S
  have : IsFiniteMeasure (volume.restrict (region S φ)) := ⟨by simpa using k⟩
  let Q : Spacetime → ℝ := fun x => ∫ y, rawLaw b P (cellsOf L g x) y *
    cellTest φ x y ∂Species.μ
  have d : IntegrableOn Q (region S φ) := by
    refine (((stationary w pm).subset j).law b (laboratory a _)).limit.congr ?_
    filter_upwards [ae_mono (Measure.restrict_mono j le_rfl) w.bounds] with x r
    have q : ∀ᵐ y ∂Species.μ, (sensors pm L).v.χ y.2 * cellsOf L g x y = cellsOf L g x y := by
      filter_upwards [r.2.2] with y o
      by_cases i : y.2 ∈ closedBall (0:Space) L
      · rw [mem_closedBall,dist_zero_right] at i
        rw [show (sensors pm L).v.χ y.2 = 1 from Rel.Transfer.Window.outer_plateau M pm _ _
          (i.trans (le_max_left L (Collision.A+7000))),one_mul]
      rw [o i,mul_zero]
    apply integral_congr_ae
    filter_upwards [(sensors pm L).raw_eq b P r.1 r.2.1 rfl q] with y l
    exact congrArg (· * cellTest φ x y) l
  obtain ⟨r,_⟩ := Column.region_strip a Q d (by
    intro t ht x hx
    apply integral_eq_zero_of_ae
    filter_upwards with y
    rw [region_off ht hx,mul_zero];rfl)
  exact r.integral_prod_left

theorem angle (pm : 0 ≤ M) (a : Test φ) (d : ∀ i, ContDiff ℝ 2 (φ i))
    (h : ∀ i, Measurable (rate i)) (bnd : Singular L rate) {A : ℝ} (ha : A ≤ S) :
    let f := fun z : ℝ × Space => cellLap φ rate (WithLp.toLp 2 z)
      (cellsOf L g (WithLp.toLp 2 z))
    Integrable f (width A) ∧ angularLimit A L g φ rate = ∫ z, f z ∂width A := by
  have sub : region A φ ⊆ slab S := fun _ y => ⟨y.1.1,y.1.2.trans_le ha⟩
  let δ := fun n : ℕ => 1 / (n+1:ℝ)
  have pd : ∀ n, 0 < δ n := fun n => by unfold δ; positivity
  have td : Tendsto δ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall pd⟩
  have l := (jump_strong a d h bnd td pd ((stationary w pm).subset sub)).limit
  apply Column.region_strip a _ l
  intro t ht x hx
  have b (i : Fin 6) : (fun p => cellTest φ (WithLp.toLp 2 (t,x)) (i,p)) =
      fun _ => 0 := funext fun p => region_off ht hx _
  unfold cellLap
  simp only [b]
  simp [AngleTest.lap,AngleTest.curve,Function.comp_def]

end Every

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
