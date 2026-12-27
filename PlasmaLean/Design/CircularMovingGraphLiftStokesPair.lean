/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphLiftStokesBound
public import PlasmaLean.Design.CircularMovingGraphMovedActual

/-! # Displacement trace interpolation in the core and shell -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace Fields.QSRank
open scoped RealInnerProductSpace

variable {Ψ : Space ≃ₜ Space} {i : CurvedFace} {U S K : Set Space}
    {V B A : Space → Space} {g : Label}

theorem TraceControl.congr {T N : Map3} (c : TraceControl T N A U)
    (m : MeasurableSet U) (eq : ∀ q, A (T q) = B (T q))
    (f : ∀ V, EqOn (frozen V A) (frozen V B) U) : TraceControl T N B U := by
  intro u cu per ε pe
  obtain ⟨C,pC,h⟩ := c u cu per ε pe
  refine ⟨C,pC,?_⟩
  intro V g cv proj
  have e : Load.energy U (frozen V A) = Load.energy U (frozen V B) := by
    apply setIntegral_congr_fun m
    intro x hx
    exact congrArg (fun y => ‖y‖^2) (f V hx)
  have b := h V g cv proj
  simp_rw [eq,e] at b
  exact b

theorem RegularMove.shell_stokes (reg : RegularMove Ψ) (i o : CurvedFace)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (axis : circle 0 ∈ core i.R i.z) (ci : IsCompact (closure (core i.R i.z)))
    (co : IsCompact (closure (core o.R o.z))) (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (F : Space → Space) (cf : ContDiff ℝ 1 F) (z : EqOn F 0 (range (movedPoint Ψ i))) :
    (∫ x in Ψ '' (core o.R o.z \ core i.R i.z), fieldDiv F x) = -movedFlux Ψ o F := by
  have op (j : CurvedFace) : IsOpen (core j.R j.z) :=
    j.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  have e : movedFlux Ψ i F = 0 := by
    have flux (q) : flux i (fluxPull Ψ F) q = 0 := by
      rw [reg.flux_eq i F,z (mem_range_self q)]
      simp
    simp [movedFlux,flux]
  rw [reg.div_change ((op o).measurableSet.diff (op i).measurableSet) cf,
    shell_gauss i o oi oo ci co axis nest
      (flux_divergence (reg.smooth.of_le (by norm_num)) reg.invert cf).1]
  change movedFlux Ψ i F - movedFlux Ψ o F = _
  rw [e,zero_sub]

/-- Both displacements satisfy the small-coefficient trace estimate using
only their own kinetic mass and their own frozen magnetic variation. -/
theorem moved_trace_control {i o : CurvedFace} {U Z Ω S : Set Space} {n : ℕ} {j : Jet S n}
    {A B D E : Map3} {l μ p q : ℝ}
    (v : TraceVacuum l j A B D E) (reg : RegularMove Ψ)
    (ref : ReferenceStack i o l μ p q U Z Ω) (axis : circle 0 ∈ core i.R i.z)
    (mi : ∀ q, Ψ (i.toTestFace.map q) = torusMap v.R v.z q)
    (mo : ∀ q, Ψ (o.toTestFace.map q) = torusMap v.S v.w q)
    (ei : Ψ '' core i.R i.z = core v.R v.z)
    (eo : Ψ '' core o.R o.z = core v.S v.w)
    (off : Disjoint (range i.toTestFace.map) (range o.toTestFace.map)) :
    TraceControl (torusMap v.R v.z) (movedNormal Ψ i) v.F (core v.R v.z) ∧
    TraceControl (torusMap v.S v.w) (movedNormal Ψ o) v.G (core v.S v.w \ core v.R v.z) := by
  obtain ⟨F,G,cf,cg,fi,_,go,_,_,ec,es⟩ := moved_extensions v
  have ki : movedPoint Ψ i = torusMap v.R v.z := funext mi
  have ko : movedPoint Ψ o = torusMap v.S v.w := funext mo
  have tf (z) : ⟪F (movedPoint Ψ i z),movedNormal Ψ i z⟫ = 0 := by
    rw [ki,fi,v.trace₁]
    exact reg.tangent_perp i mi z (v.tangent₁ z)
  have tg (z) : ⟪G (movedPoint Ψ o z),movedNormal Ψ o z⟫ = 0 := by
    rw [ko,go,v.trace₃]
    exact reg.tangent_perp o mo z (v.tangent₃ z)
  have sep : Disjoint (range (movedPoint Ψ i)) (range (movedPoint Ψ o)) := by
    rw [disjoint_left]
    rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
    exact disjoint_left.mp off (mem_range_self x) ⟨y,Ψ.injective hy⟩
  have ck : IsClosed (range (movedPoint Ψ i)) := by
    rw [ki]
    exact v.dom.inner.periodicTorus.isCompact_range_torusMap.isClosed
  have u := reg.trace_control i v.dom.ci subset_closure isClosed_empty
    (disjoint_empty _).symm cf tf (fun _ c _ => by rw [← ei]; exact reg.gauss i ref.oi axis ref.dom.ci c)
  have w := reg.trace_control o v.dom.co
    (show core v.S v.w \ core v.R v.z ⊆ closure (core v.S v.w) from sdiff_subset.trans subset_closure)
    ck sep cg tg (fun X c e => by
      have l := reg.shell_stokes i o ref.oi ref.oo axis ref.dom.ci ref.dom.co ref.nest X c e
      rw [image_sdiff Ψ.injective,eo,ei] at l
      exact l)
  rw [ki] at u
  rw [ko] at w
  exact ⟨u.congr v.dom.oi.measurableSet fi (fun V => (ec V).mono subset_closure),
    w.congr (v.dom.oo.measurableSet.diff v.dom.oi.measurableSet) go
      (fun V => (es V).mono (sdiff_subset_sdiff_left subset_closure))⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
