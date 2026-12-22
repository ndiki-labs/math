module
import all C7OuterGift
import all C7OuterTwelve
namespace Erdos556External.C7OuterLarge
open RamseyC9 ExteriorBlockReduction C7CorePeel C7CoreSides C7CoreContacts C7CorePaths C7CoreTransfer
open C7CoreExclusion C7CoreExpand C7CoreSecond C7OuterGrid C7OuterCross C7OuterSeparate C7NoGift C7OuterGift
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 26000
open scoped Classical

variable {m : Nat} {G : Graph 25} {U V : Finset (Fin m)}
variable (f : Fin m ↪ Fin 25)

theorem old (s : Shore (G.induced f) U V) : Stable G (U.map f) := by
  intro x hx y hy
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hy
  exact s.left _ hi _ hj

theorem disjoint (s : Shore (G.induced f) U V) : Disjoint (U.map f) (V.map f) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨j,hj,e⟩ := Finset.mem_map.mp hy
  exact Finset.disjoint_left.mp s.apart hi (f.injective e ▸ hj)

theorem lifted (s : Shore (G.induced f) U V) (twelve : U.card=12) (cap : V.card≤12)
    {x y : Fin 25} (hx : x∈U.map f) (hy : y∈U.map f) (w : Fin 25) :
    Long G (U.map f) (V.map f) x y w := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hy
  have choose : ∃ t,∀ l,f l=w→l=t := by
    by_cases some : ∃ l,f l=w
    · obtain ⟨l,rfl⟩ := some
      exact ⟨l,fun _ e=>f.injective e⟩
    exact ⟨i,fun l e=>(some ⟨l,e⟩).elim⟩
  obtain ⟨t,wt⟩ := choose
  obtain ⟨b,c,a,hb,hc,ha,bc,bt,ct,ai,aj,ib,ba,ca,jc⟩ := C7OuterTwelve.twelve s twelve cap hi hj t
  exact ⟨f b,f c,f a,Finset.mem_map.mpr ⟨_,hb,rfl⟩,Finset.mem_map.mpr ⟨_,hc,rfl⟩,
    Finset.mem_map.mpr ⟨_,ha,rfl⟩,fun e=>bc (f.injective e),fun e=>bt (wt _ e),
    fun e=>ct (wt _ e),fun e=>ai (f.injective e),fun e=>aj (f.injective e),ib,ba,ca,jc⟩

theorem noPair {A B : Finset (Fin 25)} (absent : ¬ContainsExact G 7) (part : Disjoint A B)
    (stable : Stable G B) {s t x y : Fin 25} (os : s∉A) (ot : t∉A) (hx : x∈A) (hy : y∈A)
    (xy : x≠y) (xs : G.Adj x s) (yt : G.Adj y t) (st : G.Adj s t)
    (long : ∀ w,Long G A B x y w) : False := by
  have bypass : ∃ w,∀ v∈B,v≠w→v≠s ∧ v≠t := by
    by_cases sb : s∈B
    · exact ⟨s,fun v h ne=>⟨ne,fun e=>stable _ sb _ (e ▸ h) st⟩⟩
    exact ⟨t,fun v h ne=>⟨diff h sb,ne⟩⟩
  obtain ⟨w,safe⟩ := bypass
  obtain ⟨b,c,a,hb,hc,ha,bc,bw,cw,ax,ay,xb,ba,ca,yc⟩ := long w
  obtain ⟨bs,bt⟩ := safe _ hb bw
  obtain ⟨cs,ct⟩ := safe _ hc cw
  have ab {i j} (h : i∈A) (k : j∈B) : i≠j := fun e=>Finset.disjoint_left.mp part h (e.symm ▸ k)
  refine closed absent x b a c y t s ?_ xb xs ba (G.symmetric ca) (G.symmetric yc) yt (G.symmetric st)
  simp [ab hx hb,ax.symm,ab hx hc,xy,diff hx ot,diff hx os,
    (ab ha hb).symm,bc,(ab hy hb).symm,bt,bs,ab ha hc,ay,
    diff ha ot,diff ha os,(ab hy hc).symm,ct,cs,diff hy ot,diff hy os,(C7TriangleGap.ne st).symm]

theorem bound (s : Shore (G.induced f) U V) (absent : ¬ContainsExact G 7) (ng : NoGift G) :
    U.card≤11 := by
  have up := limited ng (old f s)
  have cap := limited ng (old f (C7CoreSides.flip s))
  rw [Finset.card_map] at up cap
  by_contra! bad
  have twelve : U.card=12 := by omega
  have size : (U.map f).card=12 := by rw [Finset.card_map,twelve]
  have free : Stable G (U.map f)ᶜ := by
    intro a ha b hb ab
    have out := Finset.mem_compl.mp ha
    have out' := Finset.mem_compl.mp hb
    obtain ⟨x,hx,xa,_⟩ := contact (dozen ng (old f s) size a out) a
    obtain ⟨y,hy,yb,yx⟩ := contact (dozen ng (old f s) size b out') x
    exact noPair absent (disjoint f s) (old f (C7CoreSides.flip s))
      out out' hx hy yx.symm xa yb ab (lifted f s twelve cap hx hy)
  have lim := limited ng free
  rw [Finset.card_compl,size,Fintype.card_fin] at lim
  omega

#print axioms bound
end Erdos556External.C7OuterLarge
