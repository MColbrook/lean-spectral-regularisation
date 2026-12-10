module

public import RootTheoremOneOnePaperOperationCostWork

@[expose] public section
noncomputable section
namespace NLAPaperOperationCount
open DeterministicSpectralRegularisation
def fieldIndexResult (i:Instruction)(s:MachineState)(q:ℕ):ℝ:=
  let w:ℕ→ℝ:=fun h=>(s.indices h:ℝ)
  match i with
  | .indexLiteral d v _ => (Function.update w d (v:ℝ)) q
  | .indexAdd d a b _ => (Function.update w d (w a+w b)) q
  | .indexSub d a b _ => (Function.update w d (if w a<w b then 0 else w a-w b)) q
  | .indexMul d a b _ => (Function.update w d (w a*w b)) q
  | _ => w q

/-- On every successful step the emitted integer registers have exactly these
scalar images, including all untouched registers. -/
theorem match_field_index_words {p:Program}{s f:MachineState}{i:Instruction}
    (fetch:p[s.pc]?=some i)(run:step p s=some f)(q:ℕ):
    (f.indices q:ℝ)=fieldIndexResult i s q:=by
  cases i with
  | div d a b j =>
    by_cases zero:s.registers b=0
    · simp [step,fetch,zero] at run
    · simp [step,fetch,zero] at run
      subst f; rfl
  | halt => simp [step,fetch] at run
  | indexLiteral d v j | indexAdd d _ _ j | indexSub d _ _ j | indexMul d _ _ j =>
    simp [step,fetch] at run
    subst f
    by_cases h:q=d
    · subst q
      simp only [fieldIndexResult,Function.update_self,Nat.cast_add,Nat.cast_mul]
      all_goals exact (natural_field_representation _ _).2.2.2.2
    · simp [fieldIndexResult,Function.update_of_ne h]
  | _ =>
    simp [step,fetch] at run
    subst f
    rfl

theorem index_branch_matches_field {p:Program}{s f:MachineState}{a b j k:ℕ}
    (fetch:p[s.pc]?=some (.indexBranchLT a b j k))(run:step p s=some f):
    f.pc=if (s.indices a:ℝ)<(s.indices b:ℝ) then j else k:=by
  simp [step,fetch] at run
  subst f
  simp

theorem index_to_real_is_copy {p:Program}{s f:MachineState}{d a j:ℕ}
    (fetch:p[s.pc]?=some (.indexToReal d a j))(run:step p s=some f):
    f.registers d=(s.indices a:ℝ):=by
  simp [step,fetch] at run
  subst f
  simp
end NLAPaperOperationCount
end
