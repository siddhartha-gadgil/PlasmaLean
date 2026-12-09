-- evolve: parents =
-- evolve: strategy = shell-twenty-five seed
def candidate : List FlowMode := [⟨3, 4, 1⟩, ⟨4, 3, 1⟩]
theorem feasible : modeListOK candidate = true := by rfl
theorem defect_value : coeffDefect candidate = 0 := by rfl
theorem score_value : modeScore candidate = 200 := by rfl
