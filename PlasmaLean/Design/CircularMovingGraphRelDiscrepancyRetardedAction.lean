/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedMarginalPartials
public import PlasmaLean.Design.CircularMovingGraphRelColumnTensorTransport

/-! # Rotated generator and differentiated tensor probes -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace
open Column Sheet Rel.Kernel.Local.Reaction
variable (c : Coordinates) {ψ : ℝ × Space → ℝ} {j : Species.Momentum → ℝ}

def rotated (j : Species.Momentum → ℝ) (y : Species.Momentum) :=
  j (y.1,c.O.symm y.2)

theorem rotated_probe (s : Kinetic.Probe j) : Kinetic.Probe (rotated c j) := by
  intro i
  refine ⟨((s i).1.comp c.O.symm.toContinuousLinearEquiv.contDiff),?_⟩
  apply HasCompactSupport.intro ((s i).2.isCompact.image c.O.continuous)
  intro p h
  exact image_eq_zero_of_notMem_tsupport (f:=fun x => j (i,x))
    (fun a => h ⟨_,a,c.O.apply_symm_apply p⟩)

theorem action_rotated (s : Kinetic.Probe j) (e : ℝ) (E B : Space) (rate : Fin 6 → ℝ → ℝ)
    (i : Fin 6) (p : Space) :
    Kinetic.action e (c.O.symm E) (c.O.symm B) (fun k x => rate k ‖x‖) j (i,p) =
    Kinetic.action e E B (fun k x => rate k ‖x‖) (rotated c j) (i,c.O p) := by
  let a (p : Space) := rotated c j (i,p)
  have u := (rotated_probe c s i).1
  have h : (fun p => j (i,p)) = fun p => a (c.O p) := by
    simp [a,rotated]
  have g : fderiv ℝ (fun p => a (c.O p)) p =
      (fderiv ℝ a (c.O p)).comp c.O.toContinuousLinearEquiv.toContinuousLinearMap :=
    ((u.differentiable (by simp) _).hasFDerivAt.comp p
      c.O.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).fderiv
  simp only [Kinetic.action,Kinetic.velocity,h,g,lap_rotate c.O c.proper (f:=a) u,
    ContinuousLinearMap.comp_apply,c.O.norm_map]
  change fderiv ℝ a (c.O p) (c.O _) + _ = _
  rw [map_smul,map_add,c.proper,c.velocity,c.O.apply_symm_apply,c.O.apply_symm_apply]

theorem split_derivative (s : Kinetic.Probe j) (a : ContDiff ℝ 1 ψ)
    (e : ℝ) (E B : Space) (i : Fin 6) (p : Space) (x : ℝ × Space) :
    fderiv ℝ (Column.tensor ψ j i) (x.1,x.2,p)
      (1,Average.V (masses i) p,charges e i • (E + cross (Average.V (masses i) p) B)) =
    ψ x * Column.lorentzWeight e E B j (i,p) +
      j (i,p) * component ψ (1,Average.V (masses i) p) x := by
  let tx := (ContinuousLinearMap.fst ℝ ℝ Point).prod
    ((ContinuousLinearMap.fst ℝ Space Space).comp (ContinuousLinearMap.snd ℝ ℝ Point))
  let pp := (ContinuousLinearMap.snd ℝ Space Space).comp (ContinuousLinearMap.snd ℝ ℝ Point)
  let w : ℝ × Point := (x.1,x.2,p)
  have dx := (a.differentiable one_ne_zero (tx w)).hasFDerivAt.comp w tx.hasFDerivAt
  have dy := ((s i).1.differentiable (by simp) (pp w)).hasFDerivAt.comp w pp.hasFDerivAt
  have de : fderiv ℝ (Column.tensor ψ j i) w = _ := (dx.mul dy).fderiv
  rw [de]
  rfl

theorem tensor_equation (s : Kinetic.Probe j) (a : ContDiff ℝ 1 ψ)
    (e : ℝ) (E B : Spacetime → Space) (rate : Fin 6 → ℝ → ℝ)
    (F Q : Slots ℝ) (i : Fin 6) (x : ℝ × Space) (p : Space) :
    let u := WithLp.toLp 2 x
    equation masses rate F Q (kicks masses (charges e) E B F) (Column.tensor ψ j) i (u,p) =
      F i (u,p) * j (i,p) * component ψ (1,Average.V (masses i) p) x +
      (F i (u,p) * Kinetic.action e (E u) (B u) (fun h v => rate h ‖v‖) j (i,p) +
        Q i (u,p) * j (i,p)) * ψ x := by
  intro u
  let y := (u,p)
  let V := Average.V (masses i) p
  have z : (F i y,F i y • V,kicks masses (charges e) E B F i y) =
      F i y • ((1:ℝ),V,charges e i • (E u + cross V (B u))) := by
    simp only [Prod.smul_mk,smul_eq_mul,mul_one,kicks,y,V]
  unfold equation
  erw [z,map_smul,split_derivative s a e (E u) (B u) i p x]
  simp only [test,lapWeight,Column.tensor,Column.lap_scale,smul_eq_mul,Kinetic.action,
    Column.lorentzWeight,Kinetic.velocity,y,u,show ((WithLp.toLp 2 x).fst,(WithLp.toLp 2 x).snd) = x from rfl]
  ring
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
