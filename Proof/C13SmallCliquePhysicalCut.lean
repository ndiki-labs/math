module
import all C13SmallCliqueAlternatingCore

/-! Christian Hissibini, private. Charge the real cut using the same
core for the component, active-vertex and later return counts. -/
namespace Erdos556External.C13SmallCliquePhysicalCut

open RamseyC12 C12CliqueExteriorPaths C13PathsOnDisjointSets C13CliqueRestrictedEar
open C13SmallCliqueAlternatingCore (Free Component component)
open C13SmallCliqueMarkedBlocks (clique threshold base)
open C13ColourSmallCliqueReturns (Triangular)
open C13CliqueNineShortBudget (cliqueSet in_clique)
open C13CliqueTenRowLedger (row directed_rows)
open C13PartitionEdgeLedger (directed symmetric)
open C13CliqueSevenCorePeel (peel Remaining)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false

variable {n : Nat} {G : Graph n} {H L : Finset (Fin n)}

private theorem count {d : Nat} (positive : 1≤d) (apart : Disjoint H L)
    (free : Free G H L d) (dl : ∀ x∈H,d≤(row G L x).card) (dr : ∀ x∈L,d≤(row G H x).card) :
    ∃ c : Nat,H.card=d*c ∧ H.card≤L.card ∧ directed G H L=d*L.card := by
  classical
  let P := H.image (row G L)
  have real (T : Finset (Fin n)) (hT : T∈P) : ∃ a,∃ Q : Component G H L d a,Q.other=T := by
    obtain ⟨a,h,eq⟩ := Finset.mem_image.mp hT
    obtain ⟨Q⟩ := component apart d positive free dl dr h
    exact ⟨a,Q,(Q.left_rows _ Q.has).symm.trans eq⟩
  have rowCard (T : Finset (Fin n)) (hT : T∈P) : (H.filter (fun x=>row G L x=T)).card=d := by
    obtain ⟨a,Q,rfl⟩ := real T hT
    have eq : (H.filter (fun x=>row G L x=Q.other))=Q.marked := by
      ext x
      refine ⟨fun h=>?_,fun h=>Finset.mem_filter.mpr ⟨Q.marked_sub h,Q.left_rows x h⟩⟩
      obtain ⟨xH,hr⟩ := Finset.mem_filter.mp h
      obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0<Q.other.card by have := Q.other_size;omega)
      have atY : y∈row G L x := hr.symm ▸ hy
      have atX : x∈row G H y := Finset.mem_filter.mpr ⟨xH,(G.symm _ _).trans (Finset.mem_filter.mp atY).2⟩
      exact Q.right_rows y hy ▸ atX
    rw [eq,Q.marked_size]
  have leftCount : H.card=d*P.card := by
    have fiber := Finset.sum_fiberwise_of_maps_to (s:=H) (t:=P) (g:=row G L)
      (fun a h=>Finset.mem_image.mpr ⟨a,h,rfl⟩) (fun _=>(1:Nat))
    simp only [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at fiber
    rw [Finset.sum_congr rfl rowCard,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at fiber
    exact fiber.symm
  have column (y : Fin n) (hy : y∈L) : (row G H y).card=d := by
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<(row G H y).card by have := dr y hy;omega)
    obtain ⟨xH,e⟩ := Finset.mem_filter.mp hx
    obtain ⟨Q⟩ := component apart d positive free dl dr xH
    have atY : y∈row G L x := Finset.mem_filter.mpr ⟨hy,(G.symm _ _).trans e⟩
    rw [Q.right_rows y (Q.left_rows x Q.has ▸ atY),Q.marked_size]
  have cross : directed G H L=d*L.card := by
    rw [symmetric G H L,directed_rows,Finset.sum_congr rfl column,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]
  have bill := Finset.sum_le_sum (s:=H) dl
  rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm H.card d,←directed_rows,cross] at bill
  exact ⟨P.card,leftCount,Nat.le_of_mul_le_mul_left bill (by omega),cross⟩

structure Budget (G : Graph n) (H L : Finset (Fin n)) (d : Nat) where
  core : Remaining G H L (d-1) (d-1)
  parts : Nat
  marked_size : core.left.card=d*parts
  enough : d*parts≤core.right.card
  noParts : parts=0 ↔ core.right.card=0
  cut : directed G H L+(d-1)*(d*parts)≤(d-1)*(H.card+L.card)+core.right.card
  cover : ∀ y∈core.right,∃ x,∃ C : Component G core.left core.right d x,y∈C.other

theorem budget {d : Nat} (positive : 1≤d) (apart : Disjoint H L) (free : Free G H L d) :
    Nonempty (Budget G H L d) := by
  classical
  obtain ⟨P⟩ := peel G (d-1) (d-1) H L
  have dx (x : Fin n) (hx : x∈P.left) : d≤(row G P.right x).card := by
    have h := P.liveLeft x hx
    omega
  have dy (y : Fin n) (hy : y∈P.right) : d≤(row G P.left y).card := by
    have h := P.liveRight y hy
    omega
  have deep : Free G P.left P.right d := by
    rintro x hx y hy ⟨Q⟩
    exact free x (P.left_sub hx) y (P.left_sub hy)
      ⟨⟨Q.path,fun i=>Finset.union_subset_union P.left_sub P.right_sub (Q.contained i)⟩⟩
  have sep := apart.mono P.left_sub P.right_sub
  obtain ⟨c,hc,fit,cross⟩ := count positive sep deep dx dy
  have noParts : c=0 ↔ P.right.card=0 := by
    constructor
    · intro zero
      have leftZero : P.left.card=0 := by simp [hc,zero]
      by_contra! some
      obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0<P.right.card by omega)
      have cap : (row G P.left y).card≤P.left.card := Finset.card_le_card (Finset.filter_subset _ _)
      have lower := dy y hy
      omega
    intro zero
    have no : d*c=0 := by omega
    exact (Nat.mul_eq_zero.mp no).resolve_left (by omega)
  have budget := P.bill
  have split : d*P.right.card=(d-1)*P.right.card+P.right.card := by
    have step := congrArg (· * P.right.card) (show d=d-1+1 by omega)
    simpa only [Nat.add_mul,Nat.one_mul] using step
  have total := Nat.mul_add (d-1) H.card L.card
  rw [hc,cross,split] at budget
  have cover (y : Fin n) (hy : y∈P.right) : ∃ x,∃ C : Component G P.left P.right d x,y∈C.other := by
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<(row G P.left y).card by have := dy y hy;omega)
    obtain ⟨xX,e⟩ := Finset.mem_filter.mp hx
    obtain ⟨C⟩ := component sep d positive deep dx dy xX
    have atY : y∈row G P.right x := Finset.mem_filter.mpr ⟨hy,(G.symm _ _).trans e⟩
    exact ⟨x,C,C.left_rows x C.has ▸ atY⟩
  exact ⟨⟨P,c,hc,by rw [←hc];exact fit,noParts,by omega,cover⟩⟩

def degree (a : Fin 3) : Nat := (threshold a+1)/2

noncomputable def exterior (T : Triangular G) : Finset (Fin n) :=
  ((cliqueSet T.vertices) ∪ Finset.univ.map
    ⟨T.route.route.path.vertex,T.route.route.path.injective⟩)ᶜ

noncomputable def marked (T : Triangular G) : Finset (Fin n) :=
  (exterior T).filter (fun x=>2≤(attachments G T.vertices x).card)

noncomputable def light (T : Triangular G) : Finset (Fin n) := exterior T\marked T

theorem paid (T : Triangular G) (avoid : ¬G.ContainsCycle 13) :
    Nonempty (Budget G (marked T) (light T) (degree T.a)) := by
  have number : ∀ a : Fin 3,1≤degree a ∧ 12≤clique a+2*degree a ∧ 2*degree a≤10 := by decide +kernel
  obtain ⟨pos,total,long⟩ := number T.a
  apply budget pos
  · exact Finset.disjoint_left.mpr (fun _ a b=>(Finset.mem_sdiff.mp b).2 a)
  intro u hu v hv ⟨P⟩
  have uMany := (Finset.mem_filter.mp hu).2
  have vSome : 0<(attachments G T.vertices v).card := by have := (Finset.mem_filter.mp hv).2;omega
  obtain ⟨a,b,ne,first,last⟩ := distinct_labels uMany vSome
  apply avoid
  apply forbidden_length G T.vertices T.complete total long
  refine ⟨u,v,a,b,ne,first,last,P.path,fun i hit=>?_⟩
  have inside := P.contained i
  have out : P.path.vertex i∈exterior T := by
    rcases Finset.mem_union.mp inside with dense|sparse
    · exact (Finset.mem_filter.mp dense).1
    exact (Finset.mem_sdiff.mp sparse).1
  exact (Finset.mem_compl.mp out) (Finset.mem_union_left _ ((in_clique T.vertices _).mpr hit))

#print axioms paid
end Erdos556External.C13SmallCliquePhysicalCut
