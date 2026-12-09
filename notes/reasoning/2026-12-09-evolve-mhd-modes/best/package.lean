/- A real cosine mode denotes amp * cos(kx*x + ky*y) on the flat 2π-periodic torus. -/
structure FlowMode where
  kx : Int
  ky : Int
  amp : Int

def FlowMode.radiusSq (k : FlowMode) : Int := k.kx ^ 2 + k.ky ^ 2

def FlowMode.det (k l : FlowMode) : Int := k.kx * l.ky - k.ky * l.kx

def freqKey (x y : Int) : Int × Int :=
  if x < 0 ∨ (x = 0 ∧ y < 0) then (-x, -y) else (x, y)

def baseModeOK (k : FlowMode) : Bool :=
  k.kx.natAbs.ble 5 && k.ky.natAbs.ble 5 && (k.kx != 0 || k.ky != 0) &&
  k.amp.natAbs.ble 2 && (k.amp != 0)

def directionsOK : List FlowMode → Bool
  | [] => true
  | k :: rest => rest.all (fun l => k.det l != 0) && directionsOK rest

def modeListOK (modes : List FlowMode) : Bool :=
  (2 : Nat).ble modes.length && modes.length.ble 6 &&
    modes.all baseModeOK && directionsOK modes

abbrev FlowCoeff := (Int × Int) × Int

/-- The two cosine coefficients of twice the Poisson bracket contributed by one unordered pair. -/
def pairCoeffs (k l : FlowMode) : List FlowCoeff :=
  let a := k.amp * l.amp * (k.radiusSq - l.radiusSq) * k.det l
  if a == 0 then [] else
    [(freqKey (k.kx - l.kx) (k.ky - l.ky), a),
     (freqKey (k.kx + l.kx) (k.ky + l.ky), -a)]

def allCoeffs : List FlowMode → List FlowCoeff
  | [] => []
  | k :: rest => rest.flatMap (pairCoeffs k) ++ allCoeffs rest

def coeffDefect (modes : List FlowMode) : Nat :=
  let terms := allCoeffs modes
  let keys := (terms.map Prod.fst).eraseDups
  (keys.map fun key =>
    ((terms.filter (fun term => term.1 == key)).map Prod.snd).sum.natAbs).sum

def modeScore (modes : List FlowMode) : Nat :=
  100 * modes.length / (1 + coeffDefect modes)

-- evolve preamble: the measure and the constraint statements, fixed before the candidate
def evolve_measure_string (candidate : List FlowMode) : String := toString (modeScore candidate)
def evolve_statement_feasible (candidate : List FlowMode) : Prop := modeListOK candidate = true

-- evolve: parents = gen-001/paired_twentyfive, gen-001/shell25_axis
-- evolve: strategy = union and insert rotated axis
def candidate : List FlowMode := [⟨3, 4, 1⟩, ⟨4, 3, 1⟩, ⟨3, -4, 1⟩, ⟨4, -3, 1⟩, ⟨0, 5, 1⟩, ⟨5, 0, 1⟩]
theorem feasible : modeListOK candidate = true := by rfl
theorem defect_value : coeffDefect candidate = 0 := by rfl
theorem score_value : modeScore candidate = 600 := by rfl

-- evolve harness: the type of `candidate` and the statements of the proofs
def evolve_candidate_check : (List FlowMode) := candidate
theorem evolve_constraint_feasible : evolve_statement_feasible candidate := feasible
