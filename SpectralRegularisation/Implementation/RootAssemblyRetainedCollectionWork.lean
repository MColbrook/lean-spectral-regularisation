module


public import SpectralRegularisation.Implementation.RootAssemblyRetainedLabelsWork
public import SpectralRegularisation.Implementation.RootAssemblyRetainedScanWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyRetainedCollection
open DeterministicSpectralRegularisation NLARootAssemblyRetainedLabels NLARootAssemblyRetainedGather
  NLARootAssemblyRetainedScan NLARootSeedPhysicalGramVector

def values (n scores : ℕ) (s : MachineState) (i : Fin n) := s.memory (scores+2*i.val)
def fixed : List ℕ := [150010,150011,150012,150016,150017,150018]
structure Config (n x dest scores : ℕ) (cut : ℝ) (s : MachineState) : Prop where
  nword : s.indices 150010=n
  Xword : s.indices 150011=x
  destword : s.indices 150012=dest
  scoresword : s.indices 150016=scores
  one : s.indices 150017=1
  two : s.indices 150018=2
  threshold : s.registers 201=cut

theorem Config.transfer {n x dest scores : ℕ} {cut : ℝ} {s o : MachineState} (h : Config n x dest scores cut s)
    (hi : ∀ i,i∈fixed → o.indices i=s.indices i) (hr : o.registers 201=s.registers 201) : Config n x dest scores cut o :=
  ⟨(hi _ (by decide)).trans h.nword,(hi _ (by decide)).trans h.Xword,(hi _ (by decide)).trans h.destword,
    (hi _ (by decide)).trans h.scoresword,(hi _ (by decide)).trans h.one,(hi _ (by decide)).trans h.two,hr.trans h.threshold⟩

structure Accum (n x dest scores q : ℕ) (cut : ℝ) (original s : MachineState) : Prop
    extends Config n x dest scores cut s where
  pc : s.pc=0
  cursor : s.indices 150014=q
  count : s.indices 150015=(labels (values n scores original) cut q).length
  columns : ∀ i : ℕ, ∀ hi : i<(labels (values n scores original) cut q).length, ∀ hn : i<n,
    matrixColumn n dest s.memory ⟨i,hn⟩=matrixColumn n x original.memory (labels (values n scores original) cut q)[i]
  memory : ∀ a,a<dest ∨ dest+2*(n*n)≤a → s.memory a=original.memory a
  indices : ∀ i : ℕ, 150020 ≤ i → s.indices i=original.indices i
  reals : ∀ i : ℕ, 200 ≤ i → s.registers i=original.registers i

theorem copied_source (n x dest scores q : ℕ) (cut : ℝ) (original s : MachineState)
    (h : Accum n x dest scores q cut original s) (sep : x+2*n+2*(n*n)≤dest) (k : Fin n) :
    matrixColumn n x s.memory k=matrixColumn n x original.memory k := by
  apply PiLp.ext
  intro r
  have b0:=NLARootAssemblyCoordinateRound.word_bounded n x k r.val 0 r.isLt (by decide)
  have b1:=NLARootAssemblyCoordinateRound.word_bounded n x k r.val 1 r.isLt (by decide)
  have ax : x+2*(r.val*n+k.val)=NLARootAssemblyCoordinateWrite.word n x k.val r.val := by rw [NLARootAssemblyCoordinateWrite.word_eq];ring
  change Complex.mk (s.memory _) (s.memory _)=Complex.mk (original.memory _) (original.memory _)
  rw [ax,h.memory _ (Or.inl (by omega)),h.memory _ (Or.inl (by omega))]

theorem next (n x dest scores q : ℕ) (cut : ℝ) (original s : MachineState)
    (h : Accum n x dest scores q cut original s) (sep : x+2*n+2*(n*n)≤dest) (scoreEnd : scores+2*n≤dest) (lt : q<n) :
    ∃ t o,execute code t s=some o ∧ t≤28*n+44 ∧ Accum n x dest scores (q+1) cut original o := by
  classical
  let sc:=values n scores original
  let k : Fin n:=⟨q,lt⟩
  let L:=labels sc cut q
  have Lq : L.length≤q := count_le sc cut q
  let j : Fin n:=⟨L.length,by omega⟩
  have hw : s.memory (addr s)=sc k := by
    change s.memory (s.indices 150016+s.indices 150014*s.indices 150018)=original.memory (scores+2*q)
    rw [h.scoresword,h.cursor,h.two,Nat.mul_comm q 2]
    exact h.memory _ (Or.inl (by omega))
  have guard : s.indices 150014<s.indices 150010 := by rw [h.cursor,h.nword];exact lt
  have pi (i : ℕ) (hi : 150000 ≤ i) : (probe s).indices i=s.indices i := by
    have e : i≠149930 := by omega
    simp [probe,e]
  have pr (i : ℕ) (hi : 200 ≤ i) : (probe s).registers i=s.registers i := by
    have e : i≠196 := by omega
    simp [probe,e]
  by_cases yes : sc k≤cut
  · have hval : sc ⟨q,lt⟩≤cut := yes
    have ls : labels sc cut (q+1)=L++[k] := by simp [labels,lt,hval,L,k]
    obtain ⟨u,o,eu,hu,cu,rs⟩:=fetch n x dest k j (probe s) rfl
      ((pi _ (by decide)).trans h.nword) ((pi _ (by decide)).trans h.Xword) ((pi _ (by decide)).trans h.destword)
      ((pi _ (by decide)).trans h.cursor) ((pi _ (by decide)).trans h.count) sep
    have ex:=keep s o h.pc guard (by rw [hw,h.threshold];exact yes) u eu hu
    have oi (i : ℕ) (hi : 150000 ≤ i) := (rs.indices i hi).trans (pi i hi)
    have oR (i : ℕ) (hi : 200 ≤ i) := (rs.reals i hi).trans (pr i hi)
    have one : o.indices 150017=1 := (oi _ (by decide)).trans h.one
    have config : Config n x dest scores cut (accept o) := by
      apply h.toConfig.transfer
      · intro i hi
        simp [fixed] at hi
        have ne₁ : i≠150014 := by omega
        have ne₂ : i≠150015 := by omega
        simpa [accept,ne₁,ne₂] using oi i (by omega)
      · exact oR _ (by decide)
    refine ⟨_,_,ex,by omega,config,rfl,?_,?_,?_,?_,?_,?_⟩
    · simp [accept,oi 150014 (by decide),h.cursor,one]
    · change (accept o).indices 150015=(labels sc cut (q+1)).length
      simp [accept,oi 150015 (by decide),h.count,one,ls,L,sc]
    · intro i hi hn
      change i<(labels sc cut (q+1)).length at hi
      change matrixColumn n dest o.memory ⟨i,hn⟩=matrixColumn n x original.memory (labels sc cut (q+1))[i]
      simp only [ls] at hi ⊢
      by_cases old : i<L.length
      · rw [List.getElem_append_left old]
        have ne : (⟨i,hn⟩:Fin n)≠j := fun eq=> (ne_of_lt old) (congrArg Fin.val eq)
        exact (rs.other _ ne).trans (h.columns i old hn)
      · have ii : i=L.length := by simp at hi;omega
        subst i
        rw [List.getElem_append_right le_rfl]
        simpa only [Nat.sub_self,List.getElem_cons_zero] using rs.copied.trans (copied_source n x dest scores q cut original s h sep k)
    · exact fun a ha=>(rs.memory a ha).trans (h.memory a ha)
    · intro i hi
      have e₁ : i≠150014 := by omega
      have e₂ : i≠150015 := by omega
      simpa [accept,e₁,e₂] using (oi i (by omega)).trans (h.indices i hi)
    · exact fun i hi=>(oR i hi).trans (h.reals i hi)
  · have hval : ¬sc ⟨q,lt⟩≤cut := yes
    have ls : labels sc cut (q+1)=L := by simp [labels,lt,hval,L]
    have ex:=skip s h.pc guard (by rw [hw,h.threshold];exact lt_of_not_ge yes)
    have config : Config n x dest scores cut (reject (probe s)) := by
      apply h.toConfig.transfer
      · intro i hi
        simp [fixed] at hi
        rcases hi with v|v|v|v|v|v <;> subst i <;> simp [reject,probe]
      · exact pr 201 (by decide)
    refine ⟨_,_,ex,by omega,config,rfl,?_,?_,?_,h.memory,?_,fun i hi=>(pr i hi).trans (h.reals i hi)⟩
    · simp [reject,probe,h.cursor,h.one]
    · change (reject (probe s)).indices 150015=(labels sc cut (q+1)).length
      simpa [reject,probe,ls,L] using h.count
    · intro i hi hn
      change i<(labels sc cut (q+1)).length at hi
      change matrixColumn n dest s.memory ⟨i,hn⟩=matrixColumn n x original.memory (labels sc cut (q+1))[i]
      simp only [ls] at hi ⊢
      exact h.columns i hi hn
    · intro i hi
      have e : i≠150014 := by omega
      simpa [reject,e] using (pi i (by omega)).trans (h.indices i hi)

end NLARootAssemblyRetainedCollection
end
