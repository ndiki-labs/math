module
public meta import Lean.PrivateName
import all Erdos556External.TriangleEvenCycle116
import Lean

/-! Private selected relaxed budget for the r85 even threshold116 chain.
Christian Hissibini. The target and physical graph are unchanged; the new
ramp supplies order>=4k-2 and N+4b<=4delta+2. All same-base recruitment,
actual one-vertex deletion and exterior component arguments are retained.
DRAFT until all kernel/type/axiom/admission gates pass. -/
namespace Erdos556External.TriangleEvenCycle116Relaxed
open SimpleGraph Erdos556.OddWindows GraphBicycles ActualOddBase ActualCoreComponents
open PathExtension TwoPathExtension
open scoped Classical
universe u
set_option autoImplicit false
macro "triangleFact%" name:ident : term =>
 pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TriangleEvenCycle116 name.getId))

theorem cycle_of_triangle {V : Type u} [Fintype V] {k δ b : Nat}
    (G : SimpleGraph V) (large : 116≤k) (bLong : 20≤b) (kCap : k≤6*b+1)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (orderLower : 4*k-2≤Fintype.card V) (density : Fintype.card V+4*b≤4*δ+2)
    (connected : ∀ S : Set V,S.ncard<26 → (G.induce Sᶜ).Connected)
    (triangle : Path G.Adj 3) (close : G.Adj (triangle.vertex 2) (triangle.vertex 0)) :
    (labelled G).HasCycleLength (2*k) := by
  classical
  have degreeLower : k+b-1≤δ:=by omega
  let T : OddBase G 1:={
    positive:=by decide
    small:=by decide
    path:=triangle
    close:=close
    shortest:=fun s positive _ _=>positive }
  obtain ⟨initialOrder,short,initial⟩:=ModerateOddSeed.short_bicycle G minimum (by omega)
    (fun S small=>connected S (by omega)) T
  let admits:=fun p : Nat=>Nonempty (Bicycle T p)
  let p:=Nat.findGreatest admits (2*k-3)
  have pCap : p≤2*k-3:=Nat.findGreatest_le _
  have existsB : Nonempty (Bicycle T p):=
    Nat.findGreatest_spec (P:=admits) (m:=initialOrder) (n:=2*k-3) (by omega) initial
  obtain ⟨B⟩:=existsB
  have optimal (q : Nat) (room : q≤2*k-3) (witness : Nonempty (Bicycle T q)) : q≤p:=
    Nat.le_findGreatest room witness
  by_contra cycleFree
  have absent : ¬Extends B.standardDeleted := by
    intro extension
    obtain ⟨d,one,two,⟨longer⟩⟩:=(triangleFact% Erdos556External.TriangleEvenCycle116.extend_fixed_base) T B extension
    by_cases room : p+d≤2*k-3
    · have bound:=optimal (p+d) room ⟨longer⟩
      omega
    · have pair:=BicycleCyclePair.cycles T longer
      rcases (show p+d=2*k-2 ∨ p+d=2*k-1 by omega) with first|last
      · have exactLength : p+d+1+1=2*k:=by omega
        exact cycleFree (by simpa only [exactLength] using pair.2)
      · have exactLength : p+d+1=2*k:=by omega
        exact cycleFree (by simpa only [exactLength] using pair.1)
  let D:=T.deleted
  have deleted : D={T.path.vertex ⟨2,by decide⟩} := by
    ext v
    constructor
    · rintro ⟨j,hj,rfl⟩
      have index : j=(⟨2,by decide⟩ : Fin 3):=Fin.ext (by
        change j.val=2
        change j.val≠0 ∧ j.val≠1 at hj
        have:=j.isLt
        omega)
      simp only [index,Set.mem_singleton_iff]
    · intro member
      have same : v=T.path.vertex ⟨2,by decide⟩:=Set.mem_singleton_iff.mp member
      exact ⟨⟨2,by decide⟩,by decide,same.symm⟩
  have removed : D.ncard=1:=by rw [deleted];simp
  let G0:=G.induce Dᶜ
  let P : Path G0.Adj (p+1):=B.standardDeleted
  have minimum0 : ∀ v,δ-1≤degree G0.Adj v := by
    intro v
    have old:=minimum v.val
    have loss : degree G.Adj v.val≤degree G0.Adj v+1 := by
      simpa only [removed] using degree_after_deletion G D v
    omega
  have order0 : Fintype.card ↥(Dᶜ)+1=Fintype.card V := by
    simpa only [removed] using complement_order D
  have connected0 : ∀ S : Set ↥(Dᶜ),S.ncard<25 → (G0.induce Sᶜ).Connected:=
    CoupledPathComponents.connected_after_deletion G (k:=25) (allowance:=1)
      connected D (by omega)
  have absent0 : ¬Extends P:=absent
  have long : 3≤p:=B.long
  by_cases shortPath : p<61
  · exact absent0 ((triangleFact% Erdos556External.TriangleEvenCycle116.short_extension) G0 minimum0 P long (by omega) (by omega))
  · have components:=ActualExteriorComponents26.components_le_two (m:=k-2)
      G0 minimum0 (by omega) bLong (by omega) (by omega) (by omega)
      connected0 P (by omega) (by omega) absent0
    have alternatives:=BicycleLengthBound.path_length_cases G0 minimum0 P absent0 components
    rcases alternatives with all|many
    · omega
    · omega

#check cycle_of_triangle
#print axioms cycle_of_triangle
end Erdos556External.TriangleEvenCycle116Relaxed
