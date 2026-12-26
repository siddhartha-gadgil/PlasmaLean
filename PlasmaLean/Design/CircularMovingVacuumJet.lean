/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingVacuumPressure

/-! # Membership of the incident jet in the closed span of loops -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl

open Fields Set Filter Topology MeasureTheory

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}

private theorem integral_pull {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
    (Q : E →L[ℝ] F) (d : Z → E) (hd : ∀ z, Q (d z) = 0) : Q (∫ z, d z ∂ν) = 0 := by
  by_cases hi : Integrable d ν
  · rw [← Q.integral_comp_comm hi,show (fun z => Q (d z)) = fun _ => 0 from funext hd,integral_zero]
  rw [integral_undef hi,map_zero]

private theorem integral_into {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
    (L : E →L[ℝ] F) (d : Z → E) (V : Submodule ℝ F) [IsClosed (V : Set F)]
    (hd : ∀ z, L (d z) ∈ V) : L (∫ z, d z ∂ν) ∈ V :=
  (Submodule.Quotient.mk_eq_zero V).mp
    (integral_pull (ν := ν) (V.mkQL.comp L) d fun z => (Submodule.Quotient.mk_eq_zero V).mpr (hd z))

variable [TopologicalSpace Z] [OpensMeasurableSpace Z] [CompactSpace Z] [IsFiniteMeasure ν]
  {K : Set Space} [CompactSpace ↥K] {μ : ℝ}

theorem filament_layer_mem (n : ℕ)
    {m : ℝ → Space} (mer : LoopOK K m) (p : Z → Frame K)
    (cc : Continuous (fun z => (p z).centre))
    (cu : Continuous (fun z => (p z).u)) (cv : Continuous (fun z => (p z).v))
    {a : Z → ℝ} (ca : Continuous a) {b₀ : ℝ} {H : Space → Space}
    {U : Set Space} (op : IsOpen U) (sub : K ⊆ U)
    (eq : EqOn H (fun x => b₀ • filamentField μ 1 m 0 (2*Real.pi) x +
      ∫ z, a z • dipole μ (p z).centre (p z).u (p z).v x ∂ν) U) :
    jet K n H ∈ loopSpan K n μ := by
  let V := loopSpan K n μ
  let T : Submodule ℝ (Jet K n) := ⊤
  have ct : IsClosed (T : Set (Jet K n)) := isClosed_univ
  let : CompleteSpace T := ct.completeSpace_coe
  let : IsClosed (V : Set (Jet K n)) := Submodule.isClosed_topologicalClosure _
  have incl : loopSpan K n μ ≤ T := le_top
  let h : T := ⟨jet K n H,Submodule.mem_top⟩
  have e := filament_layer incl ct mer p cc cu cv ca (h := h) rfl op sub eq
  change T.subtypeL h ∈ V
  rw [e,map_add,map_smul]
  apply V.add_mem (V.smul_mem b₀ (loop_mem (le_refl V) m mer))
  let d := fun z => a z • dipoleJet incl (p z)
  exact integral_into (E := T) (F := Jet K n) (ν := ν) T.subtypeL d V fun z =>
    V.smul_mem (a z) (dipole_mem (le_refl V) (p z))

end PlasmaLean.Circular.CoilControl

namespace PlasmaLean.Circular.Construction.Flow.Persist.CurvedFace

open Set Fields Vacuum Forms CoilControl SmoothBoundary PhaseData

theorem vacuum_jet_mem (s : CurvedFace) (n : ℕ)
    (out : s.Outward (core s.R s.z))
    (cp : IsCompact (closure (core s.R s.z))) (ext : NeumannSolvable s)
    {Ω : Set Space} {H : Space → Space} (radius : ∀ a u, 0 < s.R a u)
    (thin : ∀ x ∈ closure (core s.R s.z), Metric.infDist x mirrorAxis < 1)
    (sc : closure (core s.R s.z) ⊆ Ω) (vac : VacuumField Ω H)
    {K : Set Space} [CompactSpace ↥K] (inc : K ⊆ core s.R s.z) {μ : ℝ} (hp : 0 < μ) :
    jet K n H ∈ loopSpan K n μ := by
  let _ : CompactSpace ↥angularCell :=
    isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨f,a,cc,cu,cv,ca,eq⟩ := s.vacuum_layer out cp ext radius thin sc vac inc hp
  have os : IsOpen (core s.R s.z) :=
    s.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  have small : ∀ x ∈ K, Metric.infDist x mirrorAxis < 1 :=
    fun x hx => thin x (subset_closure (inc hx))
  exact filament_layer_mem n (link_ok small) f cc cu cv ca os inc eq

end PlasmaLean.Circular.Construction.Flow.Persist.CurvedFace
