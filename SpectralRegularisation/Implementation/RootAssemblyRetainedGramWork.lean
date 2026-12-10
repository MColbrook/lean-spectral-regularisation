module


public import SpectralRegularisation.Implementation.RootAssemblyCoordinateFinishWork

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
namespace NLARootAssemblyRetainedGram
open DeterministicSpectralRegularisation NLARootAssemblyCoordinateUpdate
open NLARootSeedPhysicalGramParameters NLARootSeedPhysicalGramVector NLARootSeedPhysicalGramMath
  NLARootSeedPhysicalGramNormalize NLARootSeedGramSchmidt NLARootAssemblyCoordinateInvariant
  NLARootAssemblyCoordinateDriver

def back : ℕ := 1+updateProgram.length
def gate : Program := [.indexBranchLT 92010 150002 1 (back+1)]
def tail : Program := [.indexAdd 92010 92010 92091 0,.indexLiteral 150000 0 (back+2),.halt]
def prefixProgram : Program := embedProgram gate updateProgram tail (.copy 0 0 back)
theorem gate_slot : prefixProgram[0]?=some (.indexBranchLT 92010 150002 1 (back+1)) := by decide
theorem bump_slot : prefixProgram[back]?=some (.indexAdd 92010 92010 92091 0) := by decide
theorem reset_slot : prefixProgram[back+1]?=some (.indexLiteral 150000 0 (back+2)) := by decide
theorem halt_slot : prefixProgram[back+2]?=some .halt := by decide

def finish (s : MachineState) : MachineState :=
  {s with pc:=back+2,indices:=Function.update s.indices 150000 0}
def bump (s : MachineState) : MachineState :=
  {s with pc:=0,indices:=Function.update s.indices 92010 (s.indices 92010+s.indices 92091)}

theorem exit_run (s : MachineState) (pc : s.pc=0) (hi : s.indices 150002≤s.indices 92010) :
    execute prefixProgram 2 s=some (finish s) ∧ Halted prefixProgram (finish s) := by
  refine ⟨?_,halt_slot⟩
  simp [execute,DeterministicSpectralRegularisation.step,pc,gate_slot,reset_slot,finish,not_lt.mpr hi]

theorem advance (s o : MachineState) (pc : s.pc=0) (hi : s.indices 92010<s.indices 150002)
    (t : ℕ) (run : execute updateProgram t s=some o) (hh : Halted updateProgram o) :
    execute prefixProgram (t+3) s=some (bump o) := by
  have enter : execute prefixProgram 1 s=some (relocateState gate.length s) := by
    simp [execute,DeterministicSpectralRegularisation.step,pc,gate_slot,hi,relocateState,gate]
  have embedded:=embedProgram_execute gate updateProgram tail (.copy 0 0 back) t s o run
  have hit:=embedProgram_halt_target gate updateProgram tail (.copy 0 0 back) o hh
  change prefixProgram[gate.length+o.pc]?=some _ at hit
  have jump : execute prefixProgram 1 (relocateState gate.length o)=some {o with pc:=back} := by
    simp [execute,DeterministicSpectralRegularisation.step,hit,relocateState]
  have add : execute prefixProgram 1 {o with pc:=back}=some (bump o) := by
    simp [execute,DeterministicSpectralRegularisation.step,bump_slot,bump]
  have a:=NLAScalarTrialSelector.execute_trans prefixProgram 1 t s _ _ enter embedded
  have b:=NLAScalarTrialSelector.execute_trans prefixProgram (1+t) 1 s _ _ a jump
  have c:=NLAScalarTrialSelector.execute_trans prefixProgram (1+t+1) 1 s _ _ b add
  convert c using 2 <;> omega

theorem outside {n p : ℕ} (f : Fin n → E n) (j : Fin n) (hj : j.val<p)
    (ind : LinearIndepOn ℂ f (ids n p)) : f j∉Submodule.span ℂ (f '' Set.Iio j) := by
  have hs : ids n (j.val+1)⊆ids n p := fun i hi=>show i.val<p by
    change i.val<j.val+1 at hi;omega
  have hh:=ind.mono hs
  rw [after_ids] at hh
  exact (linearIndepOn_insert (show j∉ids n j.val from (lt_irrefl j.val))).mp hh |>.2

structure Prefix (n source output reference residual frontier p b : ℕ)
    (f : Fin n → E n) (c : Fin n → ℂ) (s : MachineState) : Prop
    extends Parameters n source output reference residual frontier s where
  pc : s.pc=0
  counter : s.indices 92010=b
  target : s.indices 150002=p
  before : b≤p
  scalars : ∀ i,c i≠0
  source_columns : ∀ i : Fin n,matrixColumn n source s.memory i=f i
  previous : ∀ i : Fin n,i.val<b → outputColumn n output s.memory i=scaledGram f c i

theorem one (n source output reference residual frontier p b : ℕ)
    (f : Fin n → E n) (c : Fin n → ℂ) (s : MachineState) (hp : p≤n) (hb : b<p)
    (ind : LinearIndepOn ℂ f (ids n p)) (h : Prefix n source output reference residual frontier p b f c s) :
    ∃ t o d,execute prefixProgram t s=some o ∧ t≤charge n ∧
      Prefix n source output reference residual frontier p (b+1) f d o ∧ Frame source frontier s o := by
  let j : Fin n := ⟨b,by omega⟩
  obtain ⟨t,o,ex,hh,ht,rr⟩:=update_current n source output reference residual frontier
    f c j h.scalars s h.pc h.toParameters h.counter h.source_columns h.previous
  have run:=advance s o h.pc (by rw [h.counter,h.target];exact hb) t ex hh
  have pm : Parameters n source output reference residual frontier (bump o) := by
    apply rr.toParameters.transfer
    intro i hi
    simp [fixedIndices] at hi
    rcases hi with e|e|e|e|e|e|e|e|e|e <;> subst i <;> simp [bump]
  have accepted:=rr.accepted (outside f j hb ind)
  let d:=updatedScale c j (computedScale o)
  have span:=h.source_span
  have cost : t+3≤charge n := by
    change t≤(44*n+28)*b+141*n+265 at ht
    have mult:=Nat.mul_le_mul_left (44*n+28) (show b≤n by omega)
    unfold charge;omega
  refine ⟨_,_,d,run,cost,?_,?_⟩
  · refine ⟨pm,rfl,by simp [bump,rr.counter,rr.one,j],?_,by omega,
      updatedScale_ne_zero c j _ h.scalars accepted.1,?_,?_⟩
    · simpa [bump,h.target] using (rr.indices 150002 (by decide)).trans h.target
    · intro i
      rw [←h.source_columns i]
      apply PiLp.ext
      intro l
      have hb₀:=NLARootAssemblyCoordinateRound.word_bounded n source i l.val 0 l.isLt (by decide)
      have hb₁:=NLARootAssemblyCoordinateRound.word_bounded n source i l.val 1 l.isLt (by decide)
      have pos : source+2*(l.val*n+i.val)=NLARootAssemblyCoordinateWrite.word n source i.val l.val := by
        rw [NLARootAssemblyCoordinateWrite.word_eq];ring
      change Complex.mk (o.memory _) (o.memory _) = Complex.mk (s.memory _) (s.memory _)
      simp only [pos,rr.memory _ (Or.inl (by omega : NLARootAssemblyCoordinateWrite.word n source i.val l.val<output+2*n*j.val)),
        rr.memory _ (Or.inl (by omega : NLARootAssemblyCoordinateWrite.word n source i.val l.val+1<output+2*n*j.val))]
    · intro i hi
      by_cases old : i.val<b
      · exact (rr.previous i old).trans (updatedScale_previous f c j i (computedScale o) old).symm
      · have ei : i=j := Fin.ext (show i.val=b by omega)
        subst i;exact accepted.2.1
  · refine ⟨fun a ha=>rr.memory a (by omega),?_,rr.reals⟩
    intro i hi
    have ne : i≠92010 := by omega
    simpa [bump,ne] using rr.indices i (by omega)

end NLARootAssemblyRetainedGram
end
