/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphBurnBoschPulse
public import PlasmaLean.Design.CircularMovingGraphBurnPlasma

/-! # One concrete controlled D–T cell for a ten-second pulse -/

@[expose] public section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Bosch
open Real Set


open MeasureTheory Fields
open PlasmaLean.Circular.Construction.Flow.Persist.Burn

/- Nominal mass data in units of 10⁻³⁰ kg, converted to m/(2J₀).
These are the central values from NIST CODATA 2022 as recorded in N-462.
These are parameters of the model, with the release fixed at 17589 keV. -/
noncomputable def D := (3343.5837768:ℝ)/320435326800000
noncomputable def Tm := (5007.3567512:ℝ)/320435326800000
noncomputable def A := (6644.6573450:ℝ)/320435326800000
noncomputable def N := (1674.92750056:ℝ)/320435326800000
noncomputable def electron := (0.91093837139:ℝ)/320435326800000

theorem nominal_mass : BirthMass D Tm A N := by
  constructor <;> norm_num [D,Tm,A,N]

theorem nominal_reduced : reduced D Tm ∈ Icc (2001:ℝ) 2005 := by
  norm_num [reduced,D,Tm]

/-- No solution, reaction moment, chamber size or electron profile input.
The conclusion concerns a single homogeneous cell with the prescribed
energy removal law. -/
theorem nominal :
    ∃ T, ∃ ht : T ∈ Icc (15:ℝ) 15.01,
      let μ := (window_filter.cut ht).law
      let k := accepted window (rate accept 52002 (reduced D Tm)) D Tm T
      ∃ u v x, Cell μ μ 0.01 10 k u v (capped T) (capped T) (alphaMean D Tm T A N) x ∧
      Pulse x 10 ∧
      13.08 < fusion x 10 / input x 10 ∧ 2.33 < netDeposit x 10 / input x 10 ∧
      ∃ i ∈ Ioo (0:ℝ) 1, ∃ j ∈ Ioo (0:ℝ) 1, ∃ l ∈ Ioo (0:ℝ) 1,
        ∃ w g, Electron.Realizes volume (energyAt electron) (Plasma.density electron i)
          (Plasma.density electron j) (Plasma.density electron l) x 10 w g := by
  obtain ⟨T,ht,u,v,x,y,_,p,_,_,f,dep⟩ :=
    pulse nominal_mass nominal_reduced accept_gate (c := 52002) (by norm_num)
      (q := 0.01) (by norm_num) (S := 10) (by norm_num)
  obtain ⟨i,hi,j,hj,l,hl,_,_,_,e⟩ := y.plasma_electrons
    (show 0 < electron by norm_num [electron])
  exact ⟨T,ht,u,v,x,y,p,f,dep,i,hi,j,hj,l,hl,e⟩

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Bosch
