/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularLiouville
public import PlasmaLean.Design.CircularFirstContact

/-! # First contact from the phase-space Lorentz equation and its variation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Liouville

open Set MeasureTheory Matrix Lorentz

def position (x : Phase) : Vec3 := ![x 0,x 1,x 2]
def velocity (x : Phase) : Vec3 := ![x 3,x 4,x 5]
def ensemble (w : ℝ → ENNReal) : Measure Phase := volume.withDensity (w ∘ speedSq)

theorem projected {x : ℝ → Phase} {t k : ℝ} {B : Vec3 → Vec3}
    (h : HasDerivAt x (lorentz k B (x t)) t) :
    HasDerivAt (fun u => position (x u)) (velocity (x t)) t ∧
    HasDerivAt (fun u => velocity (x u)) (k • (velocity (x t) ⨯₃ B (position (x t)))) t := by
  have d := hasDerivAt_pi.mp h
  constructor
  · apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact d 0
    · exact d 1
    · exact d 2
  · apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact d 3
    · exact d 4
    · exact d 5

/-- A finite launch sample of the radial-weight phase law. Neither volume
preservation nor a speed bound at positive times is assumed. -/
theorem phase_contact {a C A D width H L s M : ℝ} {B n : Vec3 → Vec3}
    {r : Vec3 → ℝ} {launch : Set Phase} {φ : ℝ → Phase → Phase}
    {J T : ℝ → Phase → Phase →L[ℝ] Phase} {w : ℝ → ENNReal}
    (geo : Geometry a C A D width B n r)
    (ha : a ≠ 0) (pl : 0 < L) (ps : 0 < s) (ph : 0 ≤ H)
    (thin : 5*(C*s/L) ≤ width)
    (hw : Measurable w)
    (ml : MeasurableSet launch) (fin : ensemble w launch ≠ ⊤)
    (joint : Continuous (fun p : Phase × ℝ => r (position (φ p.2 p.1))))
    (start : ∀ x, φ 0 x = x)
    (ode : ∀ x u, HasDerivAt (fun v => φ v x) (lorentz (a*L) B (φ u x)) u)
    (init : ∀ x, jac (J 0 x) = 1)
    (lin : ∀ x u, HasFDerivAt (lorentz (a*L) B) (T u x) (φ u x))
    (var : ∀ x u i j, HasDerivAt (fun v => jac (J v x) i j)
      ((jac (T u x) * jac (J u x)) i j) u)
    (bij : ∀ t ∈ Icc 0 H, Function.Bijective (φ t))
    (diff : ∀ t ∈ Icc 0 H, ∀ x, HasFDerivAt (φ t) (J t x) x)
    (birth : ∀ x ∈ launch, 0 ≤ r (position x) ∧ velocity x ⬝ᵥ velocity x ≤ s^2)
    (tube : Set Phase) (mt : MeasurableSet tube) (ft : ensemble w tube ≠ ⊤)
    (covers : ∀ y, r (position y) ∈ Icc 0 (5*(C*s/L)) → ‖velocity y‖ ≤ s → y ∈ tube)
    (small : (ensemble w).real tube ≤ M*(C*s/L)) :
    ((ensemble w).restrict launch).real
      (launch ∩ hits (fun x t => r (position (φ t x))) H) ≤
      M*(C*s/L) + ((5*A*C+D)*s^2/L)*H*M/3 := by
  refine first_contact (φ := φ) (pos := position) (vel := velocity)
    geo ha pl ps ph thin ml fin joint ?_ ?_ ?_ tube mt ft covers small
  · exact fun t ht => lorentz_preserves start ode init lin var t (bij t ht) (diff t ht) hw
  · intro x hx
    rw [start]
    exact birth x hx
  · exact fun x _ t _ => projected (x := fun u => φ u x) (ode x t)

end PlasmaLean.Circular.Liouville
