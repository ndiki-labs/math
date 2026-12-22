module
import all C28LongNumeric
import all C28LongCover
import all C28Q7Pressure

namespace Erdos556External.TeamC28Long7
open C28LongRuleData C28LongTree
universe u
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000

private def r290 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(1,4),31763993136⟩,⟨(1,6),30656522256⟩,⟨(2,3),31763694096⟩,⟨(2,4),31762711056⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(4,6),31516275216⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(0,3),1985229328,0,3⟩],[]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩,⟨[⟨(5,7),1985229328,5,7⟩],[]⟩]⟩
private theorem ready290 : r290.valid (C28ChordBounds.chord 10141436916173510542516872806410)=true :=
  C28LongCover.complete r290 (C28ChordBounds.chord 10141436916173510542516872806410) (by decide +kernel) (C28LongCover.check_sound r290 (by decide +kernel))
theorem value290 : Target.{u} 7 10141436916173510542516872806570 10141436918534693783951695413418 :=
  C28LongNumeric.leaf r290 (by decide) (by decide) ready290 (by decide +kernel) (by decide +kernel)
private def r291 : Rule 7 := ⟨1,1985229328,4,17185,1,4,[⟨(1,2),31763671056⟩,⟨(1,3),30627022176⟩,⟨(1,4),31763993136⟩,⟨(2,3),31763694096⟩,⟨(2,4),31762711056⟩,⟨(3,4),31764001296⟩],[]⟩
private theorem ready291 : r291.valid (C28ChordBounds.chord 10141282173668599869982510415946)=true :=
  C28LongCover.complete r291 (C28ChordBounds.chord 10141282173668599869982510415946) (by decide +kernel) (C28LongCover.check_sound r291 (by decide +kernel))
theorem value291 : Target.{u} 7 10141436916173510542516872806634 10141436918534693783951695413482 :=
  C28LongNumeric.leaf r291 (by decide) (by decide) ready291 (by decide +kernel) (by decide +kernel)
private def r295 : Rule 7 := ⟨1,1985229328,4,25649,1,6,[⟨(1,3),30627022176⟩,⟨(1,4),31761582096⟩,⟨(1,6),30656522256⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813030416⟩,⟨(4,6),31516275216⟩],[]⟩
private theorem ready295 : r295.valid (C28ChordBounds.chord 10141436916173501535455057018946)=true :=
  C28LongCover.complete r295 (C28ChordBounds.chord 10141436916173501535455057018946) (by decide +kernel) (C28LongCover.check_sound r295 (by decide +kernel))
theorem value295 : Target.{u} 7 10141436916173501535455057019114 10141436916173501535455057019114 :=
  C28LongNumeric.leaf r295 (by decide) (by decide) ready295 (by decide +kernel) (by decide +kernel)
private def r297 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,3),31197308256⟩,⟨(1,4),31761582096⟩,⟨(1,5),31191041376⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩],[⟨[⟨(2,4),1985229328,2,4⟩,⟨(2,5),1985229328,2,5⟩,⟨(3,5),1985229328,3,5⟩],[⟨(2,4),(2,5),1,31768871984⟩,⟨(2,4),(3,5),2,508302754320⟩,⟨(2,5),(3,5),1,31198642704⟩]⟩]⟩
private theorem ready297 : r297.valid (C28ChordBounds.chord 10141282176029774103805761421386)=true :=
  C28LongCover.complete r297 (C28ChordBounds.chord 10141282176029774103805761421386) (by decide +kernel) (C28LongCover.check_sound r297 (by decide +kernel))
theorem value297 : Target.{u} 7 10141436918534684776889879625962 10141436918534693784089134366954 :=
  C28LongNumeric.leaf r297 (by decide) (by decide) ready297 (by decide +kernel) (by decide +kernel)
private def r300 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,4),31763993136⟩,⟨(1,6),30656522256⟩,⟨(1,7),32231343456⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(4,6),31516275216⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩],[]⟩,⟨[⟨(0,3),1985229328,0,3⟩],[]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩,⟨[⟨(5,7),1985229328,5,7⟩],[]⟩]⟩
private theorem ready300 : r300.valid (C28ChordBounds.chord 10141436916173501535317618065486)=true :=
  C28LongCover.complete r300 (C28ChordBounds.chord 10141436916173501535317618065486) (by decide +kernel) (C28LongCover.check_sound r300 (by decide +kernel))
theorem value300 : Target.{u} 7 10141436916173501535317618065646 10141436916173501535317618065646 :=
  C28LongNumeric.leaf r300 (by decide) (by decide) ready300 (by decide +kernel) (by decide +kernel)
private def r301 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,4),31763993136⟩,⟨(1,5),31191041376⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩],[⟨[⟨(2,4),1985229328,2,4⟩,⟨(2,5),1985229328,2,5⟩,⟨(3,5),1985229328,3,5⟩],[⟨(2,4),(2,5),1,31768871984⟩,⟨(2,4),(3,5),2,508302754320⟩,⟨(2,5),(3,5),1,31198642704⟩]⟩]⟩
private theorem ready301 : r301.valid (C28ChordBounds.chord 10141282176029774103668322467918)=true :=
  C28LongCover.complete r301 (C28ChordBounds.chord 10141282176029774103668322467918) (by decide +kernel) (C28LongCover.check_sound r301 (by decide +kernel))
theorem value301 : Target.{u} 7 10141436918534684776752440672494 10141436918534684776752440672494 :=
  C28LongNumeric.leaf r301 (by decide) (by decide) ready301 (by decide +kernel) (by decide +kernel)
private def r305 : Rule 7 := ⟨1,1985229328,4,25649,1,6,[⟨(1,3),31763693856⟩,⟨(1,4),31761582096⟩,⟨(1,6),31191296016⟩,⟨(3,4),31764001296⟩,⟨(3,6),31229227536⟩,⟨(4,6),31516275216⟩],[]⟩
private theorem ready305 : r305.valid (C28ChordBounds.chord 10141436918534684776340123811846)=true :=
  C28LongCover.complete r305 (C28ChordBounds.chord 10141436918534684776340123811846) (by decide +kernel) (C28LongCover.check_sound r305 (by decide +kernel))
theorem value305 : Target.{u} 7 10141436918534684776889879625774 10141436918534684776889879625902 :=
  C28LongNumeric.leaf r305 (by decide) (by decide) ready305 (by decide +kernel) (by decide +kernel)
private def r311 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(0,5),31694472576⟩,⟨(1,2),31763671056⟩,⟨(1,4),31763993136⟩,⟨(2,3),31763694096⟩,⟨(2,5),31694804016⟩,⟨(2,7),32249239056⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(4,7),32285004336⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(0,3),1985229328,0,3⟩,⟨(5,7),1985229328,5,7⟩],[⟨(0,3),(5,7),1,32570942336⟩]⟩,⟨[⟨(4,6),1985229328,4,6⟩],[]⟩]⟩
private theorem ready311 : r311.valid (C28ChordBounds.chord 10141282173668590862233504055306)=true :=
  C28LongCover.complete r311 (C28ChordBounds.chord 10141282173668590862233504055306) (by decide +kernel) (C28LongCover.check_sound r311 (by decide +kernel))
theorem value311 : Target.{u} 7 10141282173668590862233504055306 10141436918534693783539382747342 :=
  C28LongNumeric.leaf r311 (by decide) (by decide) ready311 (by decide +kernel) (by decide +kernel)
private def r312 : Rule 7 := ⟨1,1985229328,5,274960,0,4,[⟨(0,1),31763669376⟩,⟨(0,3),30625055616⟩,⟨(1,2),31763671056⟩,⟨(1,4),31763993136⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(0,4),1914065968,0,2⟩],[]⟩,⟨[⟨(2,4),1985229328,2,4⟩],[]⟩]⟩
private theorem ready312 : r312.valid (C28ChordBounds.chord 10141282173668590862783259869194)=true :=
  C28LongCover.complete r312 (C28ChordBounds.chord 10141282173668590862783259869194) (by decide +kernel) (C28LongCover.check_sound r312 (by decide +kernel))
theorem value312 : Target.{u} 7 10141282173668590862783259869194 10141436918534693784089138561230 :=
  C28LongNumeric.leaf r312 (by decide) (by decide) ready312 (by decide +kernel) (by decide +kernel)
private def r313 : Rule 7 := ⟨1,1985229328,5,274960,0,4,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(1,4),31763993136⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(0,3),1985229328,0,3⟩,⟨(2,4),1985229328,2,4⟩],[⟨(0,3),(2,4),1,31764063104⟩]⟩,⟨[⟨(0,4),1980904528,0,2⟩],[]⟩]⟩
private theorem ready313 : r313.valid (C28ChordBounds.chord 10141282173668590862233504055338)=true :=
  C28LongCover.complete r313 (C28ChordBounds.chord 10141282173668590862233504055338) (by decide +kernel) (C28LongCover.check_sound r313 (by decide +kernel))
theorem value313 : Target.{u} 7 10141282173668590862233504055338 10141436918534693784089138561262 :=
  C28LongNumeric.leaf r313 (by decide) (by decide) ready313 (by decide +kernel) (by decide +kernel)
private def r314 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(1,2),31763671056⟩,⟨(1,4),31763993136⟩,⟨(2,3),31763694096⟩,⟨(2,5),31730270736⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(4,7),32285012496⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(0,3),1985229328,0,3⟩],[]⟩,⟨[⟨(4,6),1985229328,4,6⟩,⟨(5,7),1985229328,5,7⟩],[⟨(4,6),(5,7),2,521142546960⟩]⟩]⟩
private theorem ready314 : r314.valid (C28ChordBounds.chord 10141282173668608876632009342986)=true :=
  C28LongCover.complete r314 (C28ChordBounds.chord 10141282173668608876632009342986) (by decide +kernel) (C28LongCover.check_sound r314 (by decide +kernel))
theorem value314 : Target.{u} 7 10141282173668608876632009342986 10141282176029801125815846699242 :=
  C28LongNumeric.leaf r314 (by decide) (by decide) ready314 (by decide +kernel) (by decide +kernel)
private def r316 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,4),31763993136⟩,⟨(1,5),31730270496⟩,⟨(2,3),31763694096⟩,⟨(2,5),31730270736⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩],[⟨[⟨(2,4),1985229328,2,4⟩,⟨(3,5),1985229328,3,5⟩],[⟨(2,4),(3,5),2,508302754320⟩]⟩]⟩
private theorem ready316 : r316.valid (C28ChordBounds.chord 10141282173668608876632009342990)=true :=
  C28LongCover.complete r316 (C28ChordBounds.chord 10141282173668608876632009342990) (by decide +kernel) (C28LongCover.check_sound r316 (by decide +kernel))
theorem value316 : Target.{u} 7 10141282173668608876632009342990 10141282176029801125953285652718 :=
  C28LongNumeric.leaf r316 (by decide) (by decide) ready316 (by decide +kernel) (by decide +kernel)
private def r318 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,4),31763993136⟩,⟨(2,3),31763694096⟩,⟨(2,5),31767802896⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩],[⟨[⟨(1,3),1985229328,1,3⟩,⟨(2,4),1985229328,2,4⟩],[⟨(1,3),(2,4),2,508225009680⟩]⟩,⟨[⟨(1,5),1985221168,3,5⟩],[]⟩,⟨[⟨(3,5),1985229328,3,5⟩],[]⟩]⟩
private theorem ready318 : r318.valid (C28ChordBounds.chord 10141282173668590862233500909578)=true :=
  C28LongCover.complete r318 (C28ChordBounds.chord 10141282173668590862233500909578) (by decide +kernel) (C28LongCover.check_sound r318 (by decide +kernel))
theorem value318 : Target.{u} 7 10141282173668590862233500909578 10141436918534711798350210138350 :=
  C28LongNumeric.leaf r318 (by decide) (by decide) ready318 (by decide +kernel) (by decide +kernel)
private def r319 : Rule 7 := ⟨1,1985229328,6,6636321,1,6,[⟨(1,2),31763671056⟩,⟨(1,4),31761582096⟩,⟨(1,6),31810933296⟩,⟨(2,3),31763694096⟩,⟨(2,5),31767802896⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813030416⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩],[⟨[⟨(1,3),1985229328,1,3⟩,⟨(2,4),1985229328,2,4⟩],[⟨(1,3),(2,4),2,508225009680⟩]⟩,⟨[⟨(1,5),1985221168,3,5⟩,⟨(2,6),1985098768,4,6⟩],[⟨(1,5),(2,6),2,509259044880⟩]⟩,⟨[⟨(3,5),1985229328,3,5⟩,⟨(4,6),1985229328,4,6⟩],[⟨(3,5),(4,6),2,509294948880⟩]⟩]⟩
private theorem ready319 : r319.valid (C28ChordBounds.chord 10141282173668590862370939863050)=true :=
  C28LongCover.complete r319 (C28ChordBounds.chord 10141282173668590862370939863050) (by decide +kernel) (C28LongCover.check_sound r319 (by decide +kernel))
theorem value319 : Target.{u} 7 10141282173668590862370939863050 10141436918534711798487649091822 :=
  C28LongNumeric.leaf r319 (by decide) (by decide) ready319 (by decide +kernel) (by decide +kernel)
private def r320 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(0,2),31763665536⟩,⟨(1,2),31763671056⟩,⟨(1,4),31763993136⟩,⟨(2,3),31763694096⟩,⟨(2,4),31763997456⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,3),1985229328,0,3⟩],[]⟩,⟨[⟨(1,3),1985229328,1,3⟩],[]⟩,⟨[⟨(4,6),1985229328,4,6⟩,⟨(5,7),1985229328,5,7⟩],[⟨(4,6),(5,7),2,521142546960⟩]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩]⟩
private theorem ready320 : r320.valid (C28ChordBounds.chord 10141282173668590862233500385290)=true :=
  C28LongCover.complete r320 (C28ChordBounds.chord 10141282173668590862233500385290) (by decide +kernel) (C28LongCover.check_sound r320 (by decide +kernel))
theorem value320 : Target.{u} 7 10141282173668590862233500385290 10141436916173510541967118565578 :=
  C28LongNumeric.leaf r320 (by decide) (by decide) ready320 (by decide +kernel) (by decide +kernel)
private def r321 : Rule 7 := ⟨2,1985229328,8,1985229328,0,7,[⟨(0,1),31763669376⟩,⟨(0,2),31763665536⟩,⟨(1,2),31763671056⟩,⟨(1,4),31763993136⟩,⟨(2,3),31763694096⟩,⟨(2,4),31763997456⟩,⟨(2,5),31730270736⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(4,7),32285012496⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(0,3),1985229328,0,3⟩],[]⟩,⟨[⟨(1,3),1985229328,1,3⟩],[]⟩,⟨[⟨(4,6),1985229328,4,6⟩,⟨(5,7),1985229328,5,7⟩],[⟨(4,6),(5,7),2,521142546960⟩]⟩]⟩
private theorem ready321 : r321.valid (C28ChordBounds.chord 10141282173668608876632009867274)=true :=
  C28LongCover.complete r321 (C28ChordBounds.chord 10141282173668608876632009867274) (by decide +kernel) (C28LongCover.check_sound r321 (by decide +kernel))
theorem value321 : Target.{u} 7 10141282173668608876632009867274 10141436916173528556365628047562 :=
  C28LongNumeric.leaf r321 (by decide) (by decide) ready321 (by decide +kernel) (by decide +kernel)
end Erdos556External.TeamC28Long7
