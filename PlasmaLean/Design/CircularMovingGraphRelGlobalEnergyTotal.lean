/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGlobalEnergyDevice

/-! # Total magnetic energy with the actual static winding -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}

variable {d : 0 ≤ P.A+T*N} {F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}
    {h : ∀ i, Measurable (rate i)} {Λ δ ε : ℕ → ℝ}
    {k : ℕ → MaxwellGroup.Kernel} {S C₀ : ℝ}

open PlanarCap Rel.Mild.Pulse
variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ}

variable {Λ₀ : ℝ}

open RelBackground Vacuum PhaseData Forms

theorem coil_clearance (v : TraceVacuum l j A₀ B₀ D₀ E₀) (S : ℝ) :
    ∀ᶠ Λ : ℝ in atTop, cthickening S (Dilation.back Λ ⁻¹' closure (core v.S v.w)) ⊆
      Dilation.back Λ ⁻¹' K := by
  obtain ⟨h,ph,d⟩ := v.dom.co.exists_cthickening_subset_open isOpen_interior v.inside
  have lim : Tendsto (fun L => L⁻¹ * (|S|+1)) atTop (𝓝 0) := by
    simpa only [zero_mul] using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const (|S|+1))
  filter_upwards [eventually_gt_atTop 0,lim.eventually (gt_mem_nhds ph)] with L pl y
  intro x hx
  obtain ⟨z,a,b⟩ := mem_thickening_iff.mp
    (cthickening_subset_thickening' (by positivity : 0 < |S|+1)
      (by linarith [le_abs_self S] : S < |S|+1) _ hx)
  change Dilation.back L x ∈ K
  apply interior_subset
  apply d
  refine mem_cthickening_of_dist_le _ (Dilation.back L z) _ _ a ?_
  rw [Dilation.back,Dilation.back,dist_smul₀,Real.norm_of_nonneg (inv_pos.mpr pl).le]
  exact (mul_le_mul_of_nonneg_left b.le (inv_pos.mpr pl).le).trans y.le

/-- On a device with light-cone clearance the continuous particle inventory
satisfies the energy law with the entire magnetic field, including the
static field of the winding. The species energies include rest energy. -/
theorem WallData.total_energy
    (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (m : MemLp (H ∘ Dilation.back Λ₀) 2 volume)
    (r : ∀ n, StoppedRun v H x y e T p P P₀ R N Q L
      (Sensors.radial _ d F hi) Λ₀ (k n) h (δ n))
    {Y : Fin 6 → ℕ → Average.Spacetime → Space → ℝ} {z : ℕ → ℕ}
    {g : Fin 6 → Average.Spacetime → Space → ℝ} {J : ℝ → MaxwellGroup.State}
    (w : Pulse.Sample (fun n => (r n).time) (fun n => (r n).f) S L
      (stopBudget P T N) (fun _ => 0) (Sensors.radial _ d F hi) P Y z g)
    (run : GlobalDynamics (Sensors.radial _ d F hi) a.p P masses (charges e) rate S L (Λ₀*R+S) g
      (r 0).w (r 0).u₀ (H ∘ Dilation.back Λ₀) J)
    (pd : ∀ n, 0 < δ n) (pos : 0 < Λ₀)
    (clear : cthickening S (Dilation.back Λ₀ ⁻¹' closure (core v.S v.w)) ⊆ Dilation.back Λ₀ ⁻¹' K)
    (en : GlobalEnergy (Sensors.radial _ d F hi) a.p P S L g (r 0).w (r 0).u₀ J)
    (ps : 0 ≤ S) :
    let B := coilState m
    let X := forced (r 0).u₀ (fun s => -J s)
    let loss := totalCooling (Sensors.radial _ d F hi) a.p P L g
    ∃ E : ℝ → ℝ, ContinuousOn E (Icc 0 S) ∧
      E =ᵐ[volume.restrict (Ioc 0 S)] Sample.phaseMoment L g (Pulse.energy masses) ∧
      E 0 = Pulse.moment (Pulse.energy masses) 0 (r 0).w ∧ IntervalIntegrable loss volume 0 S ∧
      (∀ᵐ t ∂volume.restrict (Ioc 0 S), 0 ≤ loss t) ∧
      ∀ t ∈ Icc 0 S, ‖X t + B‖^2/2 + E t + (∫ r in (0:ℝ)..t, loss r) =
        ‖(r 0).u₀ + B‖^2/2 + Pulse.moment (Pulse.energy masses) 0 (r 0).w := by
  obtain ⟨E,c,eq,i,g⟩ := en.representative w run ps
  refine ⟨E,c,eq,i,w.cooling_full run ps,run.cooling_nonneg,?_⟩
  intro t ht
  have y := wall.coil_change m r w run pd pos clear ht
  dsimp only at y ⊢
  linarith only [y,g t ht]

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
