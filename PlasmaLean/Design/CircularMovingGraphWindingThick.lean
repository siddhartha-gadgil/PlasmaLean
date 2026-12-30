/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingCoilVacuum
public import PlasmaLean.Design.CircularBundlePressure
public import PlasmaLean.Design.CircularCoilPhysical

/-! # A single thick circular winding in physical space -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Winding
open Set Filter Topology Fields MeasureTheory Vacuum Real Metric
open scoped ContDiff RealInnerProductSpace
open PlasmaLean.Circular.CoilControl


variable (m : Mount) {K : Set Space} {ρ : ℝ}

/-- For a mount the only extra requirement on its centre circle
is that it avoid the observation set. -/
theorem clear_line (h : Disjoint (range m.line) K) : LoopOK K m.line := by
  have ind : LinearIndependent ℝ ![m.u,m.v] := by
    apply Orthonormal.linearIndependent
    apply orthonormal_iff_ite.mpr
    have e := (real_inner_comm m.u m.v).trans m.ort
    intro i j
    fin_cases i <;> fin_cases j <;> simp [m.hu,m.hv,m.ort,e]
  exact ⟨ring_smooth _ _ _ _,ring_periodic _ _ _ _,fun _ _ e => ring_injective m.pos ind e,
    fun t => Set.disjoint_left.mp h (mem_range_self t), ring_regular m.pos ind⟩

theorem compact_tube (ρ : ℝ) : IsCompact (m.tube ρ) :=
  (clear_line m (K := ∅) (by simp)).compact.cthickening

theorem single_current (ρ I : ℝ) :
    totalCurrent (fun _ : Fin 1 => m) ρ (fun _ => I) = m.volumeCurrent ρ I := by
  funext x
  simp [totalCurrent]

/-- Current through every meridian, global bounds, weak solenoidality,
the exterior vacuum field, cubic decay, and the exact normalized average. -/
theorem thick (hp : 0 < ρ) (h : ρ < m.R) (μ I : ℝ) :
    let J := m.volumeCurrent ρ I
    let H := volumeField μ J
    BoundedWinding μ J ∧
    (∀ x ∉ m.tube ρ, J x = 0) ∧
    (∀ t ∈ Ico 0 (2*π), ∀ p ∈ closedBall (0 : DiskPoint) ρ, J (m.path p t) = m.current ρ I p t) ∧
    (∫ p in closedBall (0 : DiskPoint) ρ, m.density ρ I p) = I ∧
    VacuumField (m.tube ρ)ᶜ H ∧
    (∃ R M : ℝ, 0 < R ∧ {x : Space | R < ‖x‖} ⊆ (m.tube ρ)ᶜ ∧
      ∀ x : Space, R < ‖x‖ → ‖H x‖ ≤ M * ‖x‖ ^ (-3 : ℝ)) ∧
    ∀ x ∉ m.tube ρ, H x = I • diskMean m.R ρ (fun p => m.field μ p x) := by
  intro J H
  have a : m.Clear ∅ ρ := ⟨hp,h,by simp⟩
  have w : BoundedWinding μ J := by
    simpa [single_current,J] using bounded_winding (fun _ : Fin 1 => m) (fun _ => a) μ (fun _ => I)
  have off : ∀ x ∉ m.tube ρ, J x = 0 := fun x hx =>
    m.current_off I (fun hy => hx (m.conductor_sub ρ hy))
  obtain ⟨vac,d⟩ := w.vacuum_decay (compact_tube m ρ) off
  refine ⟨w,off,fun _ ht _ hq => m.current_on_path h I hq ht,m.winding_cut I hp h,vac,d,?_⟩
  intro x hx
  exact (m.cartesian_field h μ I hx).2.trans (congrFun (m.winding_field μ ρ I) x)

variable [CompactSpace ↥K]

theorem clearance (h : Disjoint (range m.line) K) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, m.Clear K ρ := by
  have a := clearance_all (m := fun _ : Fin 1 => m) (fun _ => clear_line m h)
    (fun i j hij => False.elim (hij (Subsingleton.elim i j)))
  exact a.mono (fun _ h' => h'.1 0)

theorem response (h : m.Clear K ρ) (μ I : ℝ) (n : ℕ) :
    jet K n (volumeField μ (m.volumeCurrent ρ I)) = I • m.meanJet K n μ ρ := by
  let M := fun _ : Fin 1 => m
  let b := fun _ : Fin 1 => I
  have h₁ := total_jet M (fun _ => h) μ b n
  rw [winding_jets (fun _ => h) μ b n] at h₁
  simpa [M,b,single_current] using h₁.symm

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Winding
