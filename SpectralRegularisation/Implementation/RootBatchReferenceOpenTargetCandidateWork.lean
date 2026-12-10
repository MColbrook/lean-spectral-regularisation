module

public import SpectralRegularisation.Implementation.RootBatchReferenceCandidateBitControlWork
public import SpectralRegularisation.Implementation.RootBatchReferencePhysicalCellCenterWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

def openTargetCandidate:=sequenceProgram readCandidate (sequenceProgram candidateBitControl centerFromCellKeys)
def candidateIxKept(q:ℕ):Prop:=5≤q ∧ q∉[185240,185241,185242,191402,191403,191404,191405,191406,191408,191409]
def candidateReKept(q:ℕ):Prop:=4≤q ∧ q∉[191407,190440,190441,191408,190412,190413,190414,190442]
instance(q:ℕ):Decidable (candidateIxKept q):=inferInstanceAs (Decidable (_ ∧ _))
instance(q:ℕ):Decidable (candidateReKept q):=inferInstanceAs (Decidable (_ ∧ _))

theorem open_target_candidate {k T h:ℕ} (x:Fin k→ℂ) (z:ℂ) (I:GridKey)
    (a:MachineState) (pc:a.pc=0) (radix:a.registers 190368=(2:ℝ)^h)
    (stored:StoredCandidate x z T h I (a.indices 191400+4*a.indices 191401) a.memory):
    ∃ t f l u,execute openTargetCandidate t a=some f ∧ Halted openTargetCandidate f ∧ t≤42+11*Nat.clog 2 (k+1) ∧
      LocatedRange x h I l u ∧ f.indices 185241=l ∧ f.indices 191408=0 ∧
      (f.indices 191409=1 ↔ I∈acceptedKeys x z T h) ∧ (f.indices 191409=0 ∨ f.indices 191409=1) ∧
      cellCenterAt f=cellCenter (cellWidth h) I ∧ f.registers 190414=cellWidth h ∧ f.memory=a.memory ∧
      (∀ q,candidateIxKept q → f.indices q=a.indices q) ∧ ∀ q,candidateReKept q → f.registers q=a.registers q:=by
  obtain ⟨l,u,bit,r,valid,bin,record⟩:=stored
  obtain ⟨t,b,read,hb,tc,lo,tag,X,Y,bm,bi,br⟩:=read_candidate_record I l bit k a pc (r.ordered.trans r.cap) record
  let e:={b with pc:=0}
  obtain ⟨g,openB,hg,zero,on,gm,gi,gr⟩:=candidate_bit_control bit e rfl tag bin
  let e':={g with pc:=0}
  have rad:e'.registers 190368=(2:ℝ)^h:=(gr _ (by decide)).trans ((br _ (by decide) (by decide)).trans radix)
  obtain ⟨f,center,hf,ctr,w,fm,fi,fr⟩:=center_from_cell_keys e' rfl I h rad ((gr _ (by decide)).trans X) ((gr _ (by decide)).trans Y)
  have ft:f.indices 191409=bit:=(congrFun fi _).trans on
  refine ⟨_,_,l,u,execute_sequence _ _ _ _ _ _ _ read hb (execute_sequence _ _ _ _ _ _ _ openB hg center),
    halted_sequence _ _ _ (halted_sequence _ _ _ hf),?_,r,(congrFun fi _).trans ((gi _ (by decide) (by decide)).trans lo),
    (congrFun fi _).trans zero,by change f.indices 191409=1 ↔ _;rwa [ft],by change _ ∨ _;rw [show (relocateState readCandidate.length (relocateState candidateBitControl.length f)).indices 191409=bit from ft];exact bin,
    ctr,w,fm.trans (gm.trans bm),?_,?_⟩
  · change t+1+(4+1+10)≤_;omega
  · intro j gp;have ok:=gp.2;simp at ok
    exact (congrFun fi j).trans ((gi _ (by tauto) (by tauto)).trans (bi j gp.1 (by simp;tauto)))
  · intro j gp;have ok:=gp.2;simp at ok
    exact (fr j (by simp;tauto)).trans ((gr _ (by tauto)).trans (br j gp.1 (by simp;tauto)))
end NLARootBatch.MomentGeometry
end
