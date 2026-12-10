module


public import SpectralRegularisation.Implementation.RootAssemblyRetainedSortedWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblySelectedSource
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
  NLARootAssemblyRetainedCollection NLARootAssemblyRetainedGram NLARootAssemblyRetainedLabels
  NLARootAssemblyCoordinateDriver NLARootAssemblyCoordinateInvariant NLARootSeedPhysicalGramVector

def arguments : List Assignment := [
  .literal 149940 0,.add 0 150010 149940,.add 91060 150012 149940,.add 91070 150013 149940,.add 150002 150015 149940]

def load (s : MachineState) := run arguments s

theorem load_data (s : MachineState) :
    (load s).indices 0=s.indices 150010 ∧ (load s).indices 91060=s.indices 150012 ∧
    (load s).indices 91070=s.indices 150013 ∧ (load s).indices 150002=s.indices 150015 := by
  simp [load,arguments,run,applyAssignment,destination,value]

theorem load_saved (s : MachineState) (i : ℕ) (hi : i∈[150010,150012,150013]) : (load s).indices i=s.indices i := by
  simp at hi
  rcases hi with h|h|h <;> subst i <;> simp [load,arguments,run,applyAssignment,destination,value]

theorem retained_independent {n x dest scores : ℕ} {cut : ℝ} {s o : MachineState}
    (res : Outcome n x dest scores cut s o) (ind : LinearIndependent ℂ (matrixColumn n x s.memory)) :
    LinearIndepOn ℂ (matrixColumn n dest o.memory) (ids n (labels (values n scores s) cut n).length) := by
  let sc:=values n scores s
  let L:=labels sc cut n
  let inc : (ids n L.length) → Fin L.length := fun i=>⟨i.val.val,i.property⟩
  have inj : Function.Injective inc := by
    intro a b e;apply Subtype.ext;exact Fin.ext (congrArg (fun j : Fin L.length=>j.val) e)
  have linear:=ind.comp (fun i : ids n L.length=>embed sc cut n (inc i)) ((embed sc cut n).injective.comp inj)
  change LinearIndependent ℂ (fun i : ids n L.length=>matrixColumn n dest o.memory i.val)
  have eq : (fun i : ids n L.length=>matrixColumn n dest o.memory i.val) =
      (fun i : ids n L.length=>matrixColumn n x s.memory (embed sc cut n (inc i))) := by
    funext i
    exact res.columns i.val.val i.property i.val.isLt
  rw [eq];exact linear

def afterCollect : Program := sequenceProgram (program arguments) fromSourceProgram
def adaptedProgram : Program := sequenceProgram collector afterCollect

structure Result (n x dest scores : ℕ) (cut : ℝ) (s o : MachineState) : Prop where
  independent : LinearIndependent ℂ (matrixColumn n dest o.memory)
  retained : ∀ i : Fin (labels (values n scores s) cut n).length, ∀ hi : i.val<n,
    matrixColumn n dest o.memory ⟨i.val,hi⟩=matrixColumn n x s.memory (embed (values n scores s) cut n i)
  standard : ∀ i : Fin n,(labels (values n scores s) cut n).length ≤ i.val → ∃ k : Fin n,
    matrixColumn n dest o.memory i=EuclideanSpace.single k (1:ℂ)
  computed : ∃ d : Fin n→ℂ, (∀ i,d i≠0) ∧ ∀ i : Fin n,
    outputColumn n (dest+2*(n*n)) o.memory i=NLARootSeedGramSchmidt.scaledGram (matrixColumn n dest o.memory) d i
  nword : o.indices 150010=n
  destword : o.indices 150012=dest
  outword : o.indices 150013=dest+2*(n*n)
  prefix_memory : ∀ a,a<dest → o.memory a=s.memory a

/-- The only algebraic assumption is independence of the entire supplied reference eigenbasis.
All retained labels, source columns, projection tests, and positive scales come from execution. -/
theorem adapted (s : MachineState) (pc : s.pc=0)
    (ind : LinearIndependent ℂ (matrixColumn (s.indices 0) (s.indices 120002) s.memory)) :
    let n:=s.indices 0
    let x:=s.indices 120002
    let scores:=s.indices 114011
    let dest:=destBase n x scores (s.indices 31)
    let cut:=(s.registers 114001)^2
    ∃ t o,execute adaptedProgram t s=some o ∧ Halted adaptedProgram o ∧ t≤1110*(n+1)^3 ∧
      Result n x dest scores cut s o := by
  intro n x scores dest cut
  let sc:=values n scores s
  let len:=(labels sc cut n).length
  obtain ⟨u,o,eo,ho,cu,col⟩:=gather s pc
  have linear:=retained_independent col ind
  let m:=load {o with pc:=0}
  have setup:=program_correct arguments {o with pc:=0} rfl
  obtain ⟨nn,dd,oo,cc⟩:=load_data {o with pc:=0}
  have mm : m.memory=o.memory := run_memory arguments {o with pc:=0}
  have fline : LinearIndepOn ℂ (matrixColumn n dest m.memory) (ids n len) := by rw [mm];exact linear
  obtain ⟨v,z,g,d,ez,hz,cv,done',fr⟩:=from_source n dest (dest+2*(n*n)) len {m with pc:=0}
    (count_le sc cut n) fline rfl (nn.trans col.nword) (dd.trans col.destword) (oo.trans col.outputWord)
    (cc.trans col.count) le_rfl
  let w:=relocateState (program arguments).length z
  have ew:=execute_sequence (program arguments) fromSourceProgram {o with pc:=0} m z arguments.length v setup.1 setup.2.1 ez
  have hw:=halted_sequence (program arguments) fromSourceProgram z hz
  have ex:=execute_sequence collector afterCollect s o w u (arguments.length+1+v) eo ho ew
  have eq : matrixColumn n dest z.memory=g := funext done'.source_columns
  have preserved (i : ℕ) (hi : i∈[150010,150012,150013]) : z.indices i=o.indices i := by
    have early := load_saved {o with pc:=0} i hi
    have bound : 150001 ≤ i := by simp at hi;omega
    exact (fr.indices i bound).trans early
  refine ⟨_,_,ex,halted_sequence _ _ _ hw,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change u+1+(5+1+v)≤1110*(n+1)^3
    change u≤100*(n+1)^2 at cu
    nlinarith only [cu,cv,Nat.zero_le (n^3),Nat.zero_le (n^2),Nat.zero_le n]
  · change LinearIndependent ℂ (matrixColumn n dest z.memory)
    rw [eq];exact done'.independent
  · intro i hi
    change matrixColumn n dest z.memory _=_
    rw [eq,done'.original _ i.isLt]
    change matrixColumn n dest m.memory _=_
    rw [mm]
    exact col.columns i.val i.isLt hi
  · intro i hi
    obtain ⟨k,hk⟩:=done'.standard i hi
    exact ⟨k,(done'.source_columns i).trans hk⟩
  · refine ⟨d,done'.scalars,?_⟩
    intro i
    change outputColumn n (dest+2*(n*n)) z.memory i=NLARootSeedGramSchmidt.scaledGram (matrixColumn n dest z.memory) d i
    rw [eq];exact done'.output_columns i
  · exact (preserved _ (by decide)).trans col.nword
  · exact (preserved _ (by decide)).trans col.destword
  · exact (preserved _ (by decide)).trans col.outputWord
  · intro a ha
    exact (fr.memory a (Or.inl ha)).trans ((congrFun mm a).trans (col.memory a (Or.inl ha)))

end NLARootAssemblySelectedSource
end
