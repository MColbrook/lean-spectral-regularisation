module

public import SpectralRegularisation.Implementation.RootBatchPrecomputedSignedQueryWork

@[expose] public section

/-! The radix tables survive a query. This statement permits reuse of
one precomputation for succeeding signs while paying only the query
charge each time. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLARootBatch.Gather NLARootLocalStagePotential NLAResolventTrueVectors

structure Resident (bits rows n : ℕ) (H : ℤ) (M : ℕ→ℕ→ℤ) (cols bias : ℕ) (mem : ℕ→ℝ) : Prop where
  columns : ∀ j<n,mem (cols+j)=(preparePackedMatrix bits rows n H M).columns j
  biases : ∀ i<rows,mem (bias+i)=(preparePackedMatrix bits rows n H M).rowBias i

theorem Resident.transport {bits rows n cols bias : ℕ} {H : ℤ} {M : ℕ→ℕ→ℤ} {m m' : ℕ→ℝ}
    (h : Resident bits rows n H M cols bias m) (out : ℕ) (cp : cols+n≤out) (bp : bias+rows≤out)
    (fr : ∀ x,x<out → m' x=m x) : Resident bits rows n H M cols bias m' :=
  ⟨fun j hj=>(fr _ (by omega)).trans (h.columns j hj),fun i hi=>(fr _ (by omega)).trans (h.biases i hi)⟩

theorem query_resident {n : ℕ} (p : Parameters) (D : SourceData n 1 1) (z : Fin n→ℂ)
    (a f : MachineState) (ticks : ℕ) (signs : Signed p D z a f ticks)
    (s : MachineState) (pc : s.pc=0) (side : Bool) (bits rows : ℕ) (H : ℤ)
    (M : ℕ→ℕ→ℤ) (H1 : 1≤H) (radixSize : (4*n:ℤ)*H^2<(2^bits:ℕ))
    (bounds : ∀ i<rows,∀ j<n,-H≤M i j ∧ M i j≤H) (dim : s.indices 131000=n)
    (hi : s.indices 131011=rows) (kb : s.indices 131012=bits) (zb : s.indices 131022=0)
    (hBind : s.registers 131010=(H:ℝ)) (rd : s.registers 131015=((2^bits:ℕ):ℝ))
    (width : s.registers 131016=((2^bits:ℕ):ℝ)^rows)
    (res : Resident bits rows n H M (s.indices 131001) (s.indices 131013) s.memory)
    (colsOut : s.indices 131001+n≤s.indices 131014) (biasOut : s.indices 131013+rows≤s.indices 131014)
    (raw : ∀ j<n,s.memory (s.indices 131002+j)=f.memory (rawSignBase side n a+j))
    (nom : s.memory (s.indices 131023)=f.memory (nominalSignBase side n a)) :
    ∃ t g,execute signedQuery t s=some g ∧ Halted signedQuery g ∧ t≤11*n+rows*(7*bits+27)+13 ∧
      (∀ i<rows,g.memory (s.indices 131014+i)=∑ j∈Finset.range n,(s.registers 131024*(M i j:ℝ))*
        f.memory (nominalSignBase side n a+j)) ∧
      Resident bits rows n H M (s.indices 131001) (s.indices 131013) g.memory ∧
      (∀ x,(x<s.indices 131014 ∨ s.indices 131014+rows≤x) → g.memory x=s.memory x) := by
  obtain ⟨t,g,ex,h,c,val,frame⟩:=signed_group_query p D z a f ticks signs s pc side bits rows H M H1 radixSize bounds
    dim hBind hi kb zb rd width biasOut res.columns res.biases raw nom
  exact ⟨t,g,ex,h,c,val,res.transport _ colsOut biasOut (fun x hx=>frame x (Or.inl hx)),frame⟩

end NLARootBatch.Packed
end
