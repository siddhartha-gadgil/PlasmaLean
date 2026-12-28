/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGlobalEnergyFixed
public import PlasmaLean.Design.CircularMovingGraphRelGlobalEnergyCurrent
public import PlasmaLean.Design.CircularMovingGraphRelGlobalEnergyContinuous

/-! # One Maxwell field for all tests on a fixed winding -/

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

variable {Λ₀ amp : ℝ}

open RelBackground Vacuum PhaseData Forms

theorem WallData.coil_change
    (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (m : MemLp (H ∘ Dilation.back Λ₀) 2 volume)
    (r : ∀ n, StoppedRun v H x y e T p P P₀ R N Q L
      (Sensors.radial _ d F hi) Λ₀ (k n) h (δ n) amp)
    {Y : Fin 6 → ℕ → Average.Spacetime → Space → ℝ} {z : ℕ → ℕ}
    {g : Fin 6 → Average.Spacetime → Space → ℝ} {J : ℝ → MaxwellGroup.State}
    (w : Pulse.Sample (fun n => (r n).time) (fun n => (r n).f) S L
      (stopBudget P T N) (fun _ => 0) (Sensors.radial _ d F hi) P Y z g)
    (run : GlobalDynamics (Sensors.radial _ d F hi) a.p P masses (charges e) rate S L (Λ₀*R+S) g
      (r 0).w (r 0).u₀ (H ∘ Dilation.back Λ₀) J)
    (pd : ∀ n, 0 < δ n) (pos : 0 < Λ₀)
    (clear : cthickening S (Dilation.back Λ₀ ⁻¹' closure (core v.S v.w)) ⊆ Dilation.back Λ₀ ⁻¹' K)
    {t : ℝ} (ht : t ∈ Icc 0 S) :
    let B := coilState m
    let X := forced (r 0).u₀ (fun s => -J s) t
    ‖X + B‖^2 - ‖(r 0).u₀ + B‖^2 = ‖X‖^2 - ‖(r 0).u₀‖^2 := by
  let D := Dilation.back Λ₀ ⁻¹' closure (core v.S v.w)
  have cp : IsCompact D := by
    let e := (Homeomorph.smulOfNeZero Λ₀ pos.ne' : Space ≃ₜ Space)
    have z : D = e '' closure (core v.S v.w) := by
      rw [e.image_eq_preimage_symm]
      rfl
    rw [z]
    exact v.dom.co.image e.continuous
  have init n : ∀ᵐ y ∂ν, y.1 ∉ D → (r n).w y = 0 :=
    ((r n).nominal.2.1.and (r n).relative.vacant).mono fun _ a j =>
      a.2 (a.1.2.2 (fun u => j (subset_closure u)))
  obtain ⟨src,el⟩ := w.global_current_support (src := fun n => (r n).source.prefix (r n).le)
    (M := fun _ => P.A) (N := fun _ => N) (P := fun _ => Q) (R₀ := Λ₀ * R)
    (δ := δ) (p := fun n => (r n).pos.le) (D := fun n => (r n).D)
    (x := fun n => (r n).w) (Y := fun n => (r n).u₀)
    (u := fun n => prefixHistory (r n).le (r n).u)
    (fun n => (r n).pulse) run.current pd init
  obtain ⟨Ω,vac,sub,_⟩ := wall.pressure.2.2.1
  have c : ContDiff ℝ 1 (Dilation.back Λ₀) := by unfold Dilation.back; fun_prop
  refine WaveZone.coil_work cp (vac.isOpen.preimage c.continuous)
    (clear.trans (preimage_mono sub)) ?_ ?_ (coil_ae m) ?_
    ((r 0).nominal.2.2.1.mono fun _ h => ⟨_,h⟩) src el run.timeInt.neg ht
  · exact (vac.contDiffOn.of_le (by norm_num)).comp c.contDiffOn (fun _ j => j)
  · intro y hy
    rw [scaled_curl,vac.curl_eq_zero _ hy,smul_zero]
  intro y l δ
  apply (r 0).nominal.2.2.2
  intro x hx bad
  apply disjoint_left.mp δ hx
  change Dilation.back Λ₀ x ∈ closure (core v.S v.w)
  rcases bad with ⟨z,e⟩|⟨z,e⟩
  · apply closure_mono v.dom.nested
    rw [← e,← wall.first,← wall.inner,← Ψ.image_closure,i.closure_core_eq wall.ref.oi]
    exact mem_image_of_mem _ (Or.inr (mem_range_self z))
  rw [← e,← wall.last,← wall.outer,← Ψ.image_closure,o.closure_core_eq wall.ref.oo]
  exact mem_image_of_mem _ (Or.inr (mem_range_self z))

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
