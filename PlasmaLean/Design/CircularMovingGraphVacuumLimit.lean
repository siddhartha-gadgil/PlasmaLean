/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.QSContinuation
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Convergence
public import TauCeti.Analysis.InnerProductSpace.Harmonic.IteratedFDeriv

/-! # Local uniform limits of vacuum fields -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Filter Topology Fields Vacuum InnerProductSpace

/-- Harmonicity upgrades local uniform convergence to convergence of derivatives.
The divergence and curl equations therefore pass to the limit. -/
theorem vacuum_limit {U : Set Space} {F : ℕ → Space → Space} {f : Space → Space}
    (v : ∀ n, VacuumField U (F n)) (lim : TendstoLocallyUniformlyOn F f atTop U) :
    VacuumField U f := by
  have op := (v 0).isOpen
  have h : ∀ᶠ n in atTop, HarmonicOnNhd (F n) U := .of_forall fun n => (v n).harmonicOnNhd
  have hf := TauCeti.harmonicOnNhd_of_tendstoLocallyUniformlyOn op h lim
  have d := lim.iteratedFDeriv_of_harmonicOnNhd h hf op 1
  have part (x : Space) (hx : x ∈ U) (i j : Fin 3) :
      Tendsto (fun n => fderiv ℝ (F n) x (coordVec i) j) atTop
        (𝓝 (fderiv ℝ f x (coordVec i) j)) := by
    have c : Continuous (fun L : Space [×1]→L[ℝ] Space => L (fun _ => coordVec i) j) := by
      fun_prop
    simpa only [Function.comp_def,iteratedFDeriv_one_apply] using
      ((c.tendsto _).comp (d.tendsto_at hx))
  refine ⟨op,fun x hx => (hf x hx).1.contDiffWithinAt,?_,?_⟩
  · intro x hx
    have z : Tendsto (fun n => fieldDiv (F n) x) atTop (𝓝 (fieldDiv f x)) :=
      tendsto_finsetSum Finset.univ fun i _ => part x hx i i
    exact tendsto_nhds_unique z (tendsto_const_nhds.congr' (.of_forall fun n =>
      ((v n).div_eq_zero x hx).symm))
  · intro x hx
    apply (curlOp_eq_zero_iff _).mpr
    intro i j
    exact tendsto_nhds_unique (part x hx j i) ((part x hx i j).congr' (.of_forall fun n =>
      ((curlOp_eq_zero_iff _).mp ((v n).curl_eq_zero x hx) i j).symm))

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
