module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetCandidateReadWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARootBatch.MomentGeometry
structure Axis where
  offset : ℕ
  count : ℕ
  active : ℕ
  first : ℕ
  level : ℕ
def axisBase (column:Bool)(n:ℕ):ℕ:=if column then n+1 else n
def axisAt(column:Bool)(a:MachineState):Axis:=
  ⟨a.indices (axisBase column 193142),a.indices (axisBase column 193144),a.indices (axisBase column 193146),
   a.indices (axisBase column 193148),a.indices (axisBase column 193150)⟩
def taylorAxisArgs (column:Bool):List Assignment:=[
  .literal 193179 0,.mul (axisBase column 193142) 191401 193175,.add (axisBase column 193144) 193175 193179,
  .mul (axisBase column 193146) 191409 193174,.mul 193178 193172 193173,.add 193178 193178 185241,
  .mul (axisBase column 193148) 193178 193174,.add (axisBase column 193150) 193172 193179]
def taylorAxis (h k q cap ord l bit:ℕ):Axis:=⟨ord*cap,cap,bit*q,(h*k+l)*q,h⟩
theorem taylor_axis_args (column:Bool)(a:MachineState):
    axisAt column (run (taylorAxisArgs column) a)=taylorAxis (a.indices 193172) (a.indices 193173)
      (a.indices 193174) (a.indices 193175) (a.indices 191401) (a.indices 185241) (a.indices 191409):=by
  cases column <;> simp [axisAt,taylorAxisArgs,taylorAxis,axisBase,run,applyAssignment,destination,value]
def readTaylorAxis (column:Bool):=sequenceProgram readAxisCandidate (program (taylorAxisArgs column))
theorem read_taylor_axis {k T h:ℕ} (column:Bool)(x:Fin k→ℂ)(z:ℂ)(I:GridKey)
    (a:MachineState)(pc:a.pc=0)(level:a.indices 193172=h)(size:a.indices 193173=k)
    (stored:StoredCandidate x z T h I (a.indices 191400+4*a.indices 191401) a.memory):
    ∃ t f l u bit,execute (readTaylorAxis column) t a=some f ∧ Halted (readTaylorAxis column) f ∧
      t≤40+11*Nat.clog 2 (k+1) ∧ LocatedRange x h I l u ∧ (bit=1 ↔ I∈acceptedKeys x z T h) ∧
      (bit=0 ∨ bit=1) ∧ (bit=1 → l<k) ∧
      axisAt column f=taylorAxis h k (a.indices 193174) (a.indices 193175) (a.indices 191401) l bit ∧
      f.memory=a.memory ∧
      (∀ j,5≤j → j∉[185240,185241,185242,191402,191403,191404,191405,191406,191408,191409] →
        j∉(taylorAxisArgs column).map destination → f.indices j=a.indices j) ∧
      ∀ j,4≤j → j∉[191407,190440,190441,191408] → f.registers j=a.registers j:=by
  obtain ⟨t,b,l,u,bit,ex,hb,cost,r,acc,bin,nonempty,lo,on,mem,ix,reg⟩:=read_axis_candidate x z I a pc stored
  let c:MachineState:={b with pc:=0}
  have pub:=program_correct (taylorAxisArgs column) c rfl
  have actual:=taylor_axis_args column c
  have raw (j:ℕ) (low:5≤j) (safe:j∉[185240,185241,185242,191402,191403,191404,191405,191406,191408,191409]):
      c.indices j=a.indices j:=ix j low safe
  rw [raw 193172 (by decide) (by decide),raw 193173 (by decide) (by decide),raw 193174 (by decide) (by decide),
    raw 193175 (by decide) (by decide),raw 191401 (by decide) (by decide),show c.indices 185241=l from lo,
    show c.indices 191409=bit from on,level,size] at actual
  refine ⟨_,_,l,u,bit,execute_sequence _ _ _ _ _ _ _ ex hb pub.1,halted_sequence _ _ _ pub.2.1,?_,r,acc,bin,nonempty,actual,
    (run_memory _ _).trans mem,?_,?_⟩
  · change t+1+8≤_;omega
  · intro j low safe away
    apply Eq.trans _ (ix j low safe); exact run_index_outside (taylorAxisArgs column) c j (by
      intro op member eq;exact away (List.mem_map.mpr ⟨op,member,eq.symm⟩))
  · intro j low safe;exact (congrFun (run_reals (taylorAxisArgs column) c) j).trans (reg j low safe)
end NLARootBatch.LocalTarget
end
