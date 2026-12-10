module

public import SpectralRegularisation.Implementation.RootBatchRankLayoutWordsWork
public import SpectralRegularisation.Implementation.RootBatchRecoverStagingFromLogControlWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace NLARootBatch.RankStorage
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence

def compactWords (n r l : ℕ) : ℕ := 6*n + 4*(n*r) + 2*(r*l) + 4*(n*l)
def initArgs : List Assignment := [
  .literal 3 2,.literal 4 0,.mul 194061 180000 3,.mul 194062 194061 181210,
  .mul 194063 181210 181211,.mul 194063 194063 3,.mul 194064 194061 181211,
  .add 194070 113707 194061,.add 194071 194061 194061,.add 194071 194071 194061,
  .add 194071 194071 194062,.add 194071 194071 194062,.add 194071 194071 194063,
  .add 194071 194071 194064,.add 194071 194071 194064,.add 194072 31 194071,
  .add 194074 194072 4]
def scratchPorts : List ℕ := [194061,194062,194063,194064,194070,194071,194072,194074]
structure Sizes (p : ℕ→ℕ)(n r l : ℕ) : Prop where
  n0 : p 180000=n
  nodes : p 194061=2*n
  right : p 194062=2*(n*r)
  core : p 194063=2*(r*l)
  left : p 194064=2*(n*l)
theorem Sizes.total {p n r l}(h : Sizes p n r l) : gatherSize p compactFields=compactWords n r l:=by
  simp only [compactFields,gatherSize,h.nodes,h.right,h.core,h.left,h.n0,compactWords]
  omega

private def widthOps : List Assignment := [.literal 3 2,.literal 4 0,.mul 194061 180000 3,.mul 194062 194061 181210,
  .mul 194063 181210 181211,.mul 194063 194063 3,.mul 194064 194061 181211]
private def sumOps : List Assignment := [.add 194070 113707 194061,.add 194071 194061 194061,.add 194071 194071 194061,
  .add 194071 194071 194062,.add 194071 194071 194062,.add 194071 194071 194063,
  .add 194071 194071 194064,.add 194071 194071 194064]
private def tempOps : List Assignment := [.add 194072 31 194071,.add 194074 194072 4]

private theorem width_facts {s : MachineState}{n r l : ℕ}(n0 : s.indices 180000=n)(r0 : s.indices 181210=r)(l0 : s.indices 181211=l) :
    let a:=run widthOps s
    Sizes a.indices n r l ∧ a.indices 4=0 ∧ a.indices 31=s.indices 31 ∧ a.indices 113707=s.indices 113707 := by
  intro a;refine ⟨⟨n0,?_,?_,?_,?_⟩,rfl,rfl,rfl⟩
  · change s.indices 180000*2=_;rw [n0];ring
  · change s.indices 180000*2*s.indices 181210=_;rw [n0,r0];ring
  · change s.indices 181210*s.indices 181211*2=_;rw [r0,l0];ring
  · change s.indices 180000*2*s.indices 181211=_;rw [n0,l0];ring

private theorem sum_facts {a : MachineState}{n r l : ℕ}(sz : Sizes a.indices n r l) :
    let b:=run sumOps a
    b.indices 194070=a.indices 113707+2*n ∧ b.indices 194071=compactWords n r l ∧
    ∀ i : ℕ, i≠194070 → i≠194071 → b.indices i=a.indices i := by
  intro b;refine ⟨?_,?_,?_⟩
  · change a.indices 113707 + a.indices 194061=_;rw [sz.nodes]
  · change a.indices 194061+a.indices 194061+a.indices 194061+a.indices 194062+a.indices 194062+a.indices 194063+a.indices 194064+a.indices 194064=_
    rw [sz.nodes,sz.right,sz.core,sz.left];unfold compactWords;ring
  · intro i h0 h1;apply run_index_outside sumOps a i;intro op inc written
    have used : i∈sumOps.map destination:=List.mem_map.mpr ⟨op,inc,written.symm⟩
    simp [sumOps,destination] at used;omega

private theorem temp_facts (b : MachineState) (zero : b.indices 4=0) :
    let c:=run tempOps b
    c.indices 194072=b.indices 31+b.indices 194071 ∧ c.indices 194074=c.indices 194072 ∧
    ∀ i : ℕ, i≠194072 → i≠194074 → c.indices i=b.indices i := by
  intro c;refine ⟨rfl,?_,?_⟩
  · change (b.indices 31+b.indices 194071)+b.indices 4=_;rw [zero];rfl
  · intro i h0 h1;apply run_index_outside tempOps b i;intro op inc written
    have used : i∈tempOps.map destination:=List.mem_map.mpr ⟨op,inc,written.symm⟩
    simp [tempOps,destination] at used;omega
theorem init_layout {n r l : ℕ}(s : MachineState)(pc : s.pc=0)(n0 : s.indices 180000=n)(r0 : s.indices 181210=r)(l0 : s.indices 181211=l) :
    let a:=run initArgs s
    execute (program initArgs) 17 s=some a ∧ Halted (program initArgs) a ∧ a.memory=s.memory ∧ a.registers=s.registers ∧
    Sizes a.indices n r l ∧ a.indices 194070=s.indices 113707+2*n ∧ a.indices 194071=compactWords n r l ∧
    a.indices 194072=s.indices 31+compactWords n r l ∧ a.indices 194074=a.indices 194072 ∧
    ∀ i : ℕ, 20 ≤ i → i∉scratchPorts → a.indices i=s.indices i:=by
  intro a;obtain ⟨e,h,_⟩:=program_correct initArgs s pc
  have keep(i : ℕ)(hi : 20 ≤ i)(no : i∉scratchPorts) : a.indices i=s.indices i:=by
    apply run_index_outside initArgs s i;intro op inc written
    have used:i∈initArgs.map destination:=List.mem_map.mpr ⟨op,inc,written.symm⟩
    simp only [initArgs,List.map_cons,List.map_nil,destination,List.mem_cons,List.not_mem_nil,or_false] at used
    simp only [scratchPorts,List.mem_cons,List.not_mem_nil,or_false,not_or] at no;omega

  let v:=run widthOps s
  let w:=run sumOps v
  obtain ⟨sv,z4,ofront,oq⟩:=width_facts n0 r0 l0
  obtain ⟨qp,tot,mid⟩:=sum_facts sv
  have zero:w.indices 4=0:=(mid _ (by decide) (by decide)).trans z4
  obtain ⟨tmp,endc,last⟩:=temp_facts w zero
  have fromV (i : ℕ)(h0:i≠194070)(h1:i≠194071)(h2:i≠194072)(h3:i≠194074) : a.indices i=v.indices i :=
    (last i h2 h3).trans (mid i h0 h1)
  have wf : w.indices 31=s.indices 31 := (mid _ (by decide) (by decide)).trans ofront
  refine ⟨e,h,run_memory initArgs s,run_reals initArgs s,?_,?_,?_,?_,endc,keep⟩
  · exact ⟨(fromV _ (by decide) (by decide) (by decide) (by decide)).trans sv.n0,
      (fromV _ (by decide) (by decide) (by decide) (by decide)).trans sv.nodes,
      (fromV _ (by decide) (by decide) (by decide) (by decide)).trans sv.right,
      (fromV _ (by decide) (by decide) (by decide) (by decide)).trans sv.core,
      (fromV _ (by decide) (by decide) (by decide) (by decide)).trans sv.left⟩
  · exact (last _ (by decide) (by decide)).trans (qp.trans (congrArg (fun k:ℕ=>k+2*n) oq))
  · exact (last _ (by decide) (by decide)).trans tot
  · exact tmp.trans (congrArg₂ Nat.add wf tot)
end NLARootBatch.RankStorage
end
