module

public import SpectralRegularisation.Implementation.RootBatchPenaltyRadixWork
public import SpectralRegularisation.Implementation.RootBatchPhysicalRealTableWork

@[expose] public section

/-! Preprocess one real component of the explicit proxy matrix from
its strided row-major words. Frobenius control, the paper precision and
the physical quantizer discharge the range and coefficient-error bounds. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootBatch.Proxy
open DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootBatch.Packed

structure InstallPorts (p : Parameters) (a : MachineState) : Prop where
  qfirst : a.indices 131074=0
  kb : a.indices 131012=fieldBits p
  qe : a.registers 131027=penaltyMesh p
  qh : a.registers 131028=(penaltyHeight p:ℝ)
  qd : a.registers 131029=(2:ℝ)^(fieldBits p)
  count : a.indices 131070=p.n*p.n
  rawLive : ∀ i<p.n*p.n,a.indices 131071+i*a.indices 131072<a.indices 131073
  first : a.indices 131045=0
  height : a.indices 131040=p.n
  dim : a.indices 131041=p.n
  hH : a.registers 131042=(penaltyHeight p:ℝ)
  rd : a.registers 131041=((2^(fieldBits p):ℕ):ℝ)
  src : a.indices 131042=a.indices 131073
  apart : a.indices 131073+p.n*p.n≤a.indices 131043
  out : a.indices 131043+p.n≤a.indices 131044

theorem install_proxy_part (p : Parameters) (E : CMatrix p.n) (cap : frob E≤p.delta) (imag : Bool)
    (a : MachineState) (pc : a.pc=0) (m : InstallPorts p a)
    (source : ∀ i j : Fin p.n,QuantArray.atWord a (i.val*p.n+j.val)=part imag (E i j)) :
    ∃ (t : ℕ) (f : MachineState) (M : ℕ→ℕ→ℤ),
      execute realTable t a=some f ∧ Halted realTable f ∧
      t≤p.n*p.n*(7*fieldBits p+26)+4*p.n+p.n*(15*p.n+12)+10 ∧
      Resident (fieldBits p) p.n p.n (penaltyHeight p:ℤ) M (a.indices 131044) (a.indices 131043) f.memory ∧
      (∀ i<p.n,∀ j<p.n,-(penaltyHeight p:ℤ)≤M i j ∧ M i j≤(penaltyHeight p:ℤ)) ∧
      (∀ i j : Fin p.n,|penaltyMesh p*(M i.val j.val:ℝ)-part imag (E i j)|≤penaltyMesh p) ∧
      (∀ x,x<a.indices 131073 → f.memory x=a.memory x) := by
  have hn : 0<p.n:=by have:=p.order;omega
  have range (x : ℕ) (hx : x<p.n*p.n) :
      -(penaltyHeight p:ℝ)*penaltyMesh p≤QuantArray.atWord a x ∧ QuantArray.atWord a x≤(penaltyHeight p:ℝ)*penaltyMesh p:=by
    let i : Fin p.n:=⟨x/p.n,(Nat.div_lt_of_lt_mul hx)⟩
    let j : Fin p.n:=⟨x%p.n,Nat.mod_lt _ hn⟩
    have eq : i.val*p.n+j.val=x:=by exact Nat.div_add_mod' _ _
    rw [←eq,source]
    exact proxy_word_range p E cap imag i j
  obtain ⟨t,f,ex,h,c,tables,good,fr⟩:=install_real_table a pc (fieldBits p) (penaltyHeight p) p.n p.n (penaltyMesh p)
    (paper_mesh p).1 (field_width p).2.1 m.qfirst m.kb m.qe m.qh m.qd m.count m.rawLive range m.first m.height m.dim m.hH m.rd m.src m.apart m.out
  refine ⟨t,f,_,ex,h,c,tables,fun i hi j hj=>⟨(good i hi j hj).1,(good i hi j hj).2.1⟩,?_,fr⟩
  intro i j
  have ε:=(good i.val i.isLt j.val j.isLt).2.2
  rw [source i j,abs_sub_comm,mul_comm (↑(tableInteger p.n a (penaltyMesh p) i.val j.val):ℝ)] at ε
  exact ε

end NLARootBatch.Proxy
end
