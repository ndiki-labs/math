module
public meta import Lean.PrivateName
import all C26Long8Cache1
import all C26Long8Cache7
import all C26Long8Cache8
import all C28Long8Cache2
import all C28Long8Cache3
import all C28Long8Cache4
import all C28Long8Cache8
import all C24LongNumeric
import all C28LongCover

namespace Erdos556External.TeamC24Long8
open C28LongRuleData C24LongTree
universe u
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

macro "C24Long8Cache15Imported%" moduleName:ident declaration:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore moduleName.getId.eraseMacroScopes
    declaration.getId.eraseMacroScopes))

private theorem qRoof : 8≤9 := by decide

private def r687 : Rule 8 := ⟨1,36344967696,5,484401,1,7,[⟨(1,4),581517396240⟩,⟨(1,6),581583393840⟩,⟨(1,7),567780210960⟩,⟨(3,4),581519880720⟩,⟨(3,6),581585621520⟩,⟨(3,7),568386466320⟩,⟨(6,7),582342685200⟩],[⟨[⟨(1,3),36344967696,1,3⟩,⟨(4,6),36344967696,4,6⟩,⟨(4,7),36344967696,4,7⟩],[⟨(1,3),(4,6),2,9305656015120⟩,⟨(1,3),(4,7),2,9115905702160⟩,⟨(4,6),(4,7),1,582581899824⟩]⟩]⟩
private theorem ready687 : r687.valid (C28ChordBounds.chord 1329238137067094263861152300864372746)=true :=
  C28LongCover.complete r687 (C28ChordBounds.chord 1329238137067094263861152300864372746) (by decide +kernel) (C28LongCover.check_sound r687 (by decide +kernel))
theorem value687 : Target.{u} 8 21 4 1329238137067094263861152300864372746 1329258419940925430353666943279170030 :=
  C24LongNumeric.leaf r687 (by decide) (by decide) (by decide) ready687 (by decide +kernel) (by decide +kernel)
private def r688 : Rule 8 := ⟨1,36344967696,5,475937,1,7,[⟨(1,2),581519485200⟩,⟨(1,4),581519872560⟩,⟨(1,7),568386458160⟩,⟨(2,3),581519512080⟩,⟨(2,7),582273488400⟩,⟨(3,4),581519880720⟩,⟨(3,7),568386466320⟩,⟨(4,7),582309253680⟩],[⟨[⟨(1,3),36344967696,1,3⟩,⟨(2,4),36344967696,2,4⟩],[⟨(1,3),(2,4),2,9304319080720⟩]⟩]⟩
private theorem ready688 : r688.valid (C28ChordBounds.chord 1329238137067094263861152163429613578)=true :=
  C28LongCover.complete r688 (C28ChordBounds.chord 1329238137067094263861152163429613578) (by decide +kernel) (C28LongCover.check_sound r688 (by decide +kernel))
theorem value688 : Target.{u} 8 21 4 1329238137067094263861152163429613578 1329258419940925430353666943283364334 :=
  C24LongNumeric.leaf r688 (by decide) (by decide) (by decide) ready688 (by decide +kernel) (by decide +kernel)
private abbrev r689 : Rule 8 :=
  C24Long8Cache15Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.r176
private theorem ready689 : r689.valid (C28ChordBounds.chord 1329238137067094263870159362680160266)=true :=
  C24Long8Cache15Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.ready176
theorem value689 : Target.{u} 8 21 4 1329238137067094263870159362680160266 1329258419940925430362674142538105326 :=
  C24LongNumeric.leaf r689 (by decide) (by decide) (by decide) ready689 (by decide +kernel) (by decide +kernel)
private def r690 : Rule 8 := ⟨1,36344967696,6,7754801,1,7,[⟨(1,3),568386009360⟩,⟨(1,4),581519872560⟩,⟨(1,5),567782299920⟩,⟨(1,6),580412336400⟩,⟨(1,7),568386458160⟩,⟨(3,4),581519880720⟩,⟨(3,5),567897649680⟩,⟨(3,7),568386466320⟩,⟨(4,5),581524795920⟩,⟨(5,6),581587710480⟩,⟨(6,7),582342685200⟩],[⟨[⟨(3,6),36344967696,3,6⟩,⟨(4,7),36344967696,4,7⟩],[⟨(3,6),(4,7),2,9321243554320⟩]⟩,⟨[⟨(4,6),36344967696,4,6⟩,⟨(5,7),36344967696,5,7⟩],[⟨(4,6),(5,7),2,9321531585040⟩]⟩]⟩
private theorem ready690 : r690.valid (C28ChordBounds.chord 1329238137067094263861152713181233162)=true :=
  C28LongCover.complete r690 (C28ChordBounds.chord 1329238137067094263861152713181233162) (by decide +kernel) (C28LongCover.check_sound r690 (by decide +kernel))
theorem value690 : Target.{u} 8 21 4 1329238137067094263861152713181233162 1329258419940925430362674692293919214 :=
  C24LongNumeric.leaf r690 (by decide) (by decide) (by decide) ready690 (by decide +kernel) (by decide +kernel)
private abbrev r691 : Rule 8 :=
  C24Long8Cache15Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.r163
private theorem ready691 : r691.valid (C28ChordBounds.chord 1329238137067096625044393598248026122)=true :=
  C24Long8Cache15Imported% C28Long8Cache4 Erdos556External.TeamC28Long8.ready163
theorem value691 : Target.{u} 8 21 4 1329238137067096625044393598248026122 1329258419940927791545916127116526062 :=
  C24LongNumeric.leaf r691 (by decide) (by decide) (by decide) ready691 (by decide +kernel) (by decide +kernel)
private def r693 : Rule 8 := ⟨2,36344967696,8,2271560481,1,8,[⟨(1,2),581519485200⟩,⟨(1,4),581519872560⟩,⟨(1,8),588715939440⟩,⟨(2,3),581519512080⟩,⟨(2,5),581524665360⟩,⟨(3,4),581519880720⟩,⟨(3,8),589250713200⟩,⟨(4,5),581524795920⟩,⟨(5,6),581587710480⟩,⟨(6,7),582342685200⟩,⟨(7,8),590395748880⟩],[⟨[⟨(1,3),36344967696,1,3⟩,⟨(2,4),36344967696,2,4⟩],[⟨(1,3),(2,4),2,9304319080720⟩]⟩,⟨[⟨(5,7),36344967696,5,7⟩,⟨(6,8),36344967696,6,8⟩],[⟨(5,7),(6,8),2,9511093154320⟩]⟩]⟩
private theorem ready693 : r693.valid (C28ChordBounds.chord 1329238137067089541494669293781254282)=true :=
  C28LongCover.complete r693 (C28ChordBounds.chord 1329238137067089541494669293781254282) (by decide +kernel) (C28LongCover.check_sound r693 (by decide +kernel))
theorem value693 : Target.{u} 8 21 4 1329238137067089541494669293781254282 1329258419786180564187694692849942954 :=
  C24LongNumeric.leaf r693 (by decide) (by decide) (by decide) ready693 (by decide +kernel) (by decide +kernel)
private def r694 : Rule 8 := ⟨2,36344967696,8,1985229328,0,7,[⟨(0,1),581519483280⟩,⟨(0,3),581519352720⟩,⟨(0,7),563198912400⟩,⟨(1,2),581519485200⟩,⟨(1,4),581519872560⟩,⟨(2,3),581519512080⟩,⟨(2,5),581524665360⟩,⟨(2,7),563805131280⟩,⟨(3,4),581519880720⟩,⟨(4,5),581524795920⟩,⟨(5,6),581587710480⟩,⟨(6,7),582342685200⟩],[⟨[⟨(0,2),36344967696,0,2⟩,⟨(1,3),36344967696,1,3⟩],[⟨(0,2),(1,3),2,9304312255120⟩]⟩,⟨[⟨(4,6),36344967696,4,6⟩,⟨(5,7),36344967696,5,7⟩],[⟨(4,6),(5,7),2,9321531585040⟩]⟩]⟩
private theorem ready694 : r694.valid (C28ChordBounds.chord 1329238137067089541566726887819182090)=true :=
  C28LongCover.complete r694 (C28ChordBounds.chord 1329238137067089541566726887819182090) (by decide +kernel) (C28LongCover.check_sound r694 (by decide +kernel))
theorem value694 : Target.{u} 8 21 4 1329238137067089541566726887819182090 1329258419786180564259752286887870890 :=
  C24LongNumeric.leaf r694 (by decide) (by decide) (by decide) ready694 (by decide +kernel) (by decide +kernel)
private abbrev r695 : Rule 8 :=
  C24Long8Cache15Imported% C26Long8Cache1 Erdos556External.TeamC26Long8.r73
private theorem ready695 : r695.valid (C28ChordBounds.chord 1329238137067089541494669293798031370)=true :=
  C24Long8Cache15Imported% C26Long8Cache1 Erdos556External.TeamC26Long8.ready73
theorem value695 : Target.{u} 8 21 4 1329238137067089541494669293798031370 1329258419786180564259751737148834218 :=
  C24LongNumeric.leaf r695 (by decide) (by decide) (by decide) ready695 (by decide +kernel) (by decide +kernel)
private def r696 : Rule 8 := ⟨1,36344967696,6,5517840,0,5,[⟨(0,1),581519483280⟩,⟨(0,3),581519352720⟩,⟨(0,5),555177436560⟩,⟨(1,2),581519485200⟩,⟨(1,4),581519872560⟩,⟨(2,3),581519512080⟩,⟨(2,5),581524665360⟩,⟨(3,4),581519880720⟩,⟨(4,5),581524795920⟩],[⟨[⟨(0,2),36344967696,0,2⟩,⟨(1,3),36344967696,1,3⟩],[⟨(0,2),(1,3),2,9304312255120⟩]⟩,⟨[⟨(0,4),34669483056,0,2⟩,⟨(1,5),36344959536,3,5⟩],[⟨(0,4),(1,5),2,9304410305680⟩]⟩,⟨[⟨(2,4),36344967696,2,4⟩,⟨(3,5),36344967696,3,5⟩],[⟨(2,4),(3,5),2,9304412557840⟩]⟩]⟩
private theorem ready696 : r696.valid (C28ChordBounds.chord 1329238137067089541494669843553845258)=true :=
  C28LongCover.complete r696 (C28ChordBounds.chord 1329238137067089541494669843553845258) (by decide +kernel) (C28LongCover.check_sound r696 (by decide +kernel))
theorem value696 : Target.{u} 8 21 4 1329238137067089541494669843553845258 1329258419786180564259752286904648106 :=
  C24LongNumeric.leaf r696 (by decide) (by decide) (by decide) ready696 (by decide +kernel) (by decide +kernel)
private def r697 : Rule 8 := ⟨1,36344967696,6,7754801,1,7,[⟨(1,4),581519872560⟩,⟨(1,7),582255592800⟩,⟨(3,4),581519880720⟩,⟨(3,7),582289016160⟩,⟨(4,5),581524795920⟩,⟨(5,6),581587710480⟩,⟨(6,7),582342685200⟩],[⟨[⟨(1,3),36344967696,1,3⟩],[]⟩,⟨[⟨(1,5),36344959536,3,5⟩,⟨(1,6),36344959536,3,6⟩,⟨(4,7),36344967696,4,7⟩],[⟨(1,5),(1,6),1,581600629808⟩,⟨(1,5),(4,7),2,9321205306720⟩,⟨(1,6),(4,7),2,9321243546160⟩]⟩,⟨[⟨(3,5),36344967696,3,5⟩,⟨(3,6),36344967696,3,6⟩],[⟨(3,5),(3,6),1,581602726928⟩]⟩,⟨[⟨(4,6),36344967696,4,6⟩,⟨(5,7),36344967696,5,7⟩],[⟨(4,6),(5,7),2,9321531585040⟩]⟩]⟩
private theorem ready697 : r697.valid (C28ChordBounds.chord 1329238137067089541494669293781254218)=true :=
  C28LongCover.complete r697 (C28ChordBounds.chord 1329238137067089541494669293781254218) (by decide +kernel) (C28LongCover.check_sound r697 (by decide +kernel))
theorem value697 : Target.{u} 8 21 4 1329238137067089541494669293781254218 1329258419786180564259752286904648170 :=
  C24LongNumeric.leaf r697 (by decide) (by decide) (by decide) ready697 (by decide +kernel) (by decide +kernel)
private def r698 : Rule 8 := ⟨1,36344967696,5,344865,1,5,[⟨(1,2),581519485200⟩,⟨(1,3),581519511840⟩,⟨(1,4),581519872560⟩,⟨(1,5),581524603680⟩,⟨(2,3),581519512080⟩,⟨(2,5),581524665360⟩,⟨(3,4),581519880720⟩,⟨(3,5),581524734240⟩,⟨(4,5),581524795920⟩],[⟨[⟨(2,4),36344967696,2,4⟩],[]⟩]⟩
private theorem ready698 : r698.valid (C28ChordBounds.chord 1329238137067089541494669293781254158)=true :=
  C28LongCover.complete r698 (C28ChordBounds.chord 1329238137067089541494669293781254158) (by decide +kernel) (C28LongCover.check_sound r698 (by decide +kernel))
theorem value698 : Target.{u} 8 21 4 1329238137067089541494669293781254158 1329258419786180564259752286904648174 :=
  C24LongNumeric.leaf r698 (by decide) (by decide) (by decide) ready698 (by decide +kernel) (by decide +kernel)
private def r699 : Rule 8 := ⟨1,36344967696,6,7754801,1,7,[⟨(1,4),581519872560⟩,⟨(1,7),568386458160⟩,⟨(3,4),581519880720⟩,⟨(3,7),568386466320⟩,⟨(4,5),581524795920⟩,⟨(5,6),581587710480⟩,⟨(6,7),582342685200⟩],[⟨[⟨(1,3),36344967696,1,3⟩],[]⟩,⟨[⟨(1,5),36344959536,3,5⟩,⟨(1,6),36344959536,3,6⟩,⟨(4,7),36344967696,4,7⟩],[⟨(1,5),(1,6),1,581600629808⟩,⟨(1,5),(4,7),2,9115906150960⟩,⟨(1,6),(4,7),2,9321243546160⟩]⟩,⟨[⟨(3,5),36344967696,3,5⟩,⟨(3,6),36344967696,3,6⟩],[⟨(3,5),(3,6),1,581602726928⟩]⟩,⟨[⟨(4,6),36344967696,4,6⟩,⟨(5,7),36344967696,5,7⟩],[⟨(4,6),(5,7),2,9321531585040⟩]⟩]⟩
private theorem ready699 : r699.valid (C28ChordBounds.chord 1329238137067094263861152163426467850)=true :=
  C28LongCover.complete r699 (C28ChordBounds.chord 1329238137067094263861152163426467850) (by decide +kernel) (C28LongCover.check_sound r699 (by decide +kernel))
theorem value699 : Target.{u} 8 21 4 1329238137067094263861152163426467850 1329258419786185286626235156549861870 :=
  C24LongNumeric.leaf r699 (by decide) (by decide) (by decide) ready699 (by decide +kernel) (by decide +kernel)
private abbrev r700 : Rule 8 :=
  C24Long8Cache15Imported% C28Long8Cache2 Erdos556External.TeamC28Long8.r80
private theorem ready700 : r700.valid (C28ChordBounds.chord 1329238137067089541494670393292881930)=true :=
  C24Long8Cache15Imported% C28Long8Cache2 Erdos556External.TeamC28Long8.ready80
theorem value700 : Target.{u} 8 21 4 1329238137067089541494670393292881930 1329258419786185286626236256061489646 :=
  C24LongNumeric.leaf r700 (by decide) (by decide) (by decide) ready700 (by decide +kernel) (by decide +kernel)
private def r701 : Rule 8 := ⟨1,36344967696,6,6636321,1,6,[⟨(1,2),581519485200⟩,⟨(1,4),581519872560⟩,⟨(2,3),581519512080⟩,⟨(2,5),581524665360⟩,⟨(2,6),581273007120⟩,⟨(3,4),581519880720⟩,⟨(4,5),581524795920⟩,⟨(4,6),581273137680⟩,⟨(5,6),581587710480⟩],[⟨[⟨(1,3),36344967696,1,3⟩,⟨(2,4),36344967696,2,4⟩],[⟨(1,3),(2,4),2,9304319080720⟩]⟩,⟨[⟨(1,5),36344959536,3,5⟩,⟨(1,6),36344959536,3,6⟩,⟨(3,6),36344967696,3,6⟩],[⟨(1,5),(1,6),1,581600629808⟩,⟨(1,5),(3,6),1,581602400528⟩,⟨(1,6),(3,6),1,581233699088⟩]⟩,⟨[⟨(3,5),36344967696,3,5⟩],[]⟩]⟩
private theorem ready701 : r701.valid (C28ChordBounds.chord 1329238137221832046405341828143644682)=true :=
  C28LongCover.complete r701 (C28ChordBounds.chord 1329238137221832046405341828143644682) (by decide +kernel) (C28LongCover.check_sound r701 (by decide +kernel))
theorem value701 : Target.{u} 8 21 4 1329238137221832046405341828143644682 1329258419940927791536908790423880174 :=
  C24LongNumeric.leaf r701 (by decide) (by decide) (by decide) ready701 (by decide +kernel) (by decide +kernel)
private def r702 : Rule 8 := ⟨1,36344967696,6,6636321,1,6,[⟨(1,2),581519485200⟩,⟨(1,4),581519872560⟩,⟨(2,3),581519512080⟩,⟨(2,4),581518529040⟩,⟨(2,5),581524665360⟩,⟨(2,6),581584507920⟩,⟨(3,4),581519880720⟩,⟨(4,5),581524795920⟩,⟨(4,6),581586727440⟩,⟨(5,6),581587710480⟩],[⟨[⟨(1,3),36344967696,1,3⟩],[]⟩,⟨[⟨(1,5),36344959536,3,5⟩,⟨(1,6),36344959536,3,6⟩],[⟨(1,5),(1,6),1,581600629808⟩]⟩,⟨[⟨(3,5),36344967696,3,5⟩,⟨(3,6),36344967696,3,6⟩],[⟨(3,5),(3,6),1,581602726928⟩]⟩]⟩
private theorem ready702 : r702.valid (C28ChordBounds.chord 1329238137067089541503676493035995146)=true :=
  C28LongCover.complete r702 (C28ChordBounds.chord 1329238137067089541503676493035995146) (by decide +kernel) (C28LongCover.check_sound r702 (by decide +kernel))
theorem value702 : Target.{u} 8 21 4 1329238137067089541503676493035995146 1329258419940927791545915989678621166 :=
  C24LongNumeric.leaf r702 (by decide) (by decide) (by decide) ready702 (by decide +kernel) (by decide +kernel)
theorem value737 : Target.{u} 8 21 4 1329238137067089541539705290054959114 1329258419940927791581944786693390830 :=
  C24LongNumeric.leaf r702 (by decide) (by decide) (by decide) ready702 (by decide +kernel) (by decide +kernel)
private abbrev r703 : Rule 8 :=
  C24Long8Cache15Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.r135
private theorem ready703 : r703.valid (C28ChordBounds.chord 1329238137067089541494669431220207626)=true :=
  C24Long8Cache15Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.ready135
theorem value703 : Target.{u} 8 21 4 1329238137067089541494669431220207626 1329238137531324139875491080354660846 :=
  C24LongNumeric.leaf r703 (by decide) (by decide) (by decide) ready703 (by decide +kernel) (by decide +kernel)
theorem value722 : Target.{u} 8 21 4 1329238137067089541494669431220207642 1329258419631442781715563859138052606 :=
  C24LongNumeric.leaf r703 (by decide) (by decide) (by decide) ready703 (by decide +kernel) (by decide +kernel)
private def r704 : Rule 8 := ⟨1,36344967696,6,7750433,1,7,[⟨(1,2),581519485200⟩,⟨(1,4),581517396240⟩,⟨(1,6),581583524400⟩,⟨(1,7),559223830800⟩,⟨(2,3),581519512080⟩,⟨(3,4),581519880720⟩,⟨(3,6),581585621520⟩,⟨(3,7),559796532240⟩,⟨(6,7),582342685200⟩],[⟨[⟨(1,3),36344967696,1,3⟩,⟨(2,4),36344967696,2,4⟩],[⟨(1,3),(2,4),2,9304319080720⟩]⟩,⟨[⟨(2,6),36344837136,4,6⟩,⟨(2,7),36344837136,4,7⟩],[⟨(2,6),(2,7),1,582548345904⟩]⟩,⟨[⟨(4,6),36344967696,4,6⟩,⟨(4,7),36344967696,4,7⟩],[⟨(4,6),(4,7),1,582581899824⟩]⟩]⟩
private theorem ready704 : r704.valid (C28ChordBounds.chord 1329238137067089541494670530731835402)=true :=
  C28LongCover.complete r704 (C28ChordBounds.chord 1329238137067089541494670530731835402) (by decide +kernel) (C28LongCover.check_sound r704 (by decide +kernel))
theorem value704 : Target.{u} 8 21 4 1329238137067089541494670530731835402 1329238137531324139875492179866288622 :=
  C24LongNumeric.leaf r704 (by decide) (by decide) (by decide) ready704 (by decide +kernel) (by decide +kernel)
private def r705 : Rule 8 := ⟨1,36344967696,7,124076833,1,7,[⟨(1,2),581519485200⟩,⟨(1,4),581517396240⟩,⟨(1,6),581583524400⟩,⟨(1,7),577556992560⟩,⟨(2,3),581519512080⟩,⟨(2,5),581524665360⟩,⟨(3,4),581519880720⟩,⟨(3,6),581585621520⟩,⟨(3,7),577559089680⟩,⟨(4,5),581524795920⟩,⟨(5,6),581587710480⟩,⟨(5,7),577561178640⟩,⟨(6,7),582342685200⟩],[⟨[⟨(1,3),36344967696,1,3⟩,⟨(2,4),36344967696,2,4⟩],[⟨(1,3),(2,4),2,9304319080720⟩]⟩,⟨[⟨(1,5),36344959536,3,5⟩,⟨(2,6),36344837136,4,6⟩,⟨(2,7),36344837136,4,7⟩],[⟨(1,5),(2,6),2,9305620502800⟩,⟨(1,5),(2,7),2,9241195993360⟩,⟨(2,6),(2,7),1,582548345904⟩]⟩,⟨[⟨(3,5),36344967696,3,5⟩,⟨(4,6),36344967696,4,6⟩,⟨(4,7),36344967696,4,7⟩],[⟨(3,5),(4,6),2,9305656472080⟩,⟨(3,5),(4,7),2,9241231962640⟩,⟨(4,6),(4,7),1,582581899824⟩]⟩]⟩
private theorem ready705 : r705.valid (C28ChordBounds.chord 1329258419476693193165093378471493642)=true :=
  C28LongCover.complete r705 (C28ChordBounds.chord 1329258419476693193165093378471493642) (by decide +kernel) (C28LongCover.check_sound r705 (by decide +kernel))
theorem value705 : Target.{u} 8 21 4 1329258419476693193165093378471493642 1329258419940927791545916127117574638 :=
  C24LongNumeric.leaf r705 (by decide) (by decide) (by decide) ready705 (by decide +kernel) (by decide +kernel)
private abbrev r706 : Rule 8 :=
  C24Long8Cache15Imported% C26Long8Cache7 Erdos556External.TeamC26Long8.r341
private theorem ready706 : r706.valid (C28ChordBounds.chord 1329238137067089541494669293780205594)=true :=
  C24Long8Cache15Imported% C26Long8Cache7 Erdos556External.TeamC26Long8.ready341
theorem value706 : Target.{u} 8 21 4 1329238137067089541494669293780205594 1329258419940927791536908790418113022 :=
  C24LongNumeric.leaf r706 (by decide) (by decide) (by decide) ready706 (by decide +kernel) (by decide +kernel)
theorem value707 : Target.{u} 8 21 4 1329238137067089541494669293780729882 1329258419631442781715562622182228478 :=
  C24LongNumeric.leaf r706 (by decide) (by decide) (by decide) ready706 (by decide +kernel) (by decide +kernel)
theorem value710 : Target.{u} 8 21 4 1329238137067089541503676493034946586 1329258419631438059358088051302859262 :=
  C24LongNumeric.leaf r706 (by decide) (by decide) (by decide) ready706 (by decide +kernel) (by decide +kernel)
private def r708 : Rule 8 := ⟨1,36344967696,5,480289,1,7,[⟨(1,2),581519485200⟩,⟨(1,4),581519872560⟩,⟨(1,5),581524595520⟩,⟨(1,7),572968215360⟩,⟨(2,4),581519876880⟩,⟨(2,5),581524656960⟩,⟨(2,7),572968276800⟩,⟨(4,5),581524795920⟩,⟨(4,7),572968415760⟩],[⟨[⟨(5,7),36344967696,5,7⟩],[]⟩]⟩
private theorem ready708 : r708.valid (C28ChordBounds.chord 1329238137376574551316014362505510938)=true :=
  C28LongCover.complete r708 (C28ChordBounds.chord 1329238137376574551316014362505510938) (by decide +kernel) (C28LongCover.check_sound r708 (by decide +kernel))
theorem value708 : Target.{u} 8 21 4 1329238137376574551316014362505510938 1329258419940927791536907690907009534 :=
  C24LongNumeric.leaf r708 (by decide) (by decide) (by decide) ready708 (by decide +kernel) (by decide +kernel)
private def r711 : Rule 8 := ⟨1,36344967696,5,484673,1,7,[⟨(1,4),581519872560⟩,⟨(1,5),581524595520⟩,⟨(1,6),581583385920⟩,⟨(1,7),572968215360⟩,⟨(4,5),581524795920⟩,⟨(4,6),581586727440⟩,⟨(4,7),572968415760⟩,⟨(5,6),581587710480⟩,⟨(6,7),582342685200⟩],[⟨[⟨(5,7),36344967696,5,7⟩],[]⟩]⟩
private theorem ready711 : r711.valid (C28ChordBounds.chord 1329238137376574551325021561759727642)=true :=
  C28LongCover.complete r711 (C28ChordBounds.chord 1329238137376574551325021561759727642) (by decide +kernel) (C28LongCover.check_sound r711 (by decide +kernel))
theorem value711 : Target.{u} 8 21 4 1329238137376574551325021561759727642 1329258419940923069179433120027640318 :=
  C24LongNumeric.leaf r711 (by decide) (by decide) (by decide) ready711 (by decide +kernel) (by decide +kernel)
private def r712 : Rule 8 := ⟨1,36344967696,6,7684897,1,7,[⟨(1,2),581519485200⟩,⟨(1,4),581519872560⟩,⟨(1,5),581524595520⟩,⟨(1,7),568386458160⟩,⟨(2,3),581519512080⟩,⟨(2,4),581518529040⟩,⟨(2,7),567831663120⟩,⟨(3,4),581519880720⟩,⟨(3,7),568386466320⟩,⟨(4,5),581524795920⟩,⟨(4,7),569475674640⟩],[⟨[⟨(1,3),36344967696,1,3⟩,⟨(2,5),36344967696,2,5⟩],[⟨(1,3),(2,5),2,9304411312960⟩]⟩,⟨[⟨(3,5),36344967696,3,5⟩],[]⟩,⟨[⟨(5,7),36344967696,5,7⟩],[]⟩]⟩
private theorem ready712 : r712.valid (C28ChordBounds.chord 1329238137067094263870159362680160282)=true :=
  C28LongCover.complete r712 (C28ChordBounds.chord 1329238137067094263870159362680160282) (by decide +kernel) (C28LongCover.check_sound r712 (by decide +kernel))
theorem value712 : Target.{u} 8 21 4 1329238137067094263870159362680160282 1329258419940927791545915989672854014 :=
  C24LongNumeric.leaf r712 (by decide) (by decide) (by decide) ready712 (by decide +kernel) (by decide +kernel)
private abbrev r714 : Rule 8 :=
  C24Long8Cache15Imported% C28Long8Cache8 Erdos556External.TeamC28Long8.r312
private theorem ready714 : r714.valid (C28ChordBounds.chord 1329238137067089541494669293784399898)=true :=
  C24Long8Cache15Imported% C28Long8Cache8 Erdos556External.TeamC28Long8.ready312
theorem value714 : Target.{u} 8 21 4 1329238137067089541494669293784399898 1329258419940927791536908790422831614 :=
  C24LongNumeric.leaf r714 (by decide) (by decide) (by decide) ready714 (by decide +kernel) (by decide +kernel)
private abbrev r716 : Rule 8 :=
  C24Long8Cache15Imported% C28Long8Cache8 Erdos556External.TeamC28Long8.r320
private theorem ready716 : r716.valid (C28ChordBounds.chord 1329238137067089541494669431219159066)=true :=
  C24Long8Cache15Imported% C28Long8Cache8 Erdos556External.TeamC28Long8.ready320
theorem value716 : Target.{u} 8 21 4 1329238137067089541494669431219159066 1329238137531324139857477781355233790 :=
  C24LongNumeric.leaf r716 (by decide) (by decide) (by decide) ready716 (by decide +kernel) (by decide +kernel)
private abbrev r717 : Rule 8 :=
  C24Long8Cache15Imported% C28Long8Cache8 Erdos556External.TeamC28Long8.r321
private theorem ready717 : r717.valid (C28ChordBounds.chord 1329258419476693193165093378470445082)=true :=
  C24Long8Cache15Imported% C28Long8Cache8 Erdos556External.TeamC28Long8.ready321
theorem value717 : Target.{u} 8 21 4 1329258419476693193165093378470445082 1329258419940927791527901728606519806 :=
  C24LongNumeric.leaf r717 (by decide) (by decide) (by decide) ready717 (by decide +kernel) (by decide +kernel)
private def r718 : Rule 8 := ⟨1,36344967696,6,7754801,1,7,[⟨(1,3),581517284160⟩,⟨(1,4),581517396240⟩,⟨(1,5),581524595520⟩,⟨(1,6),581583393840⟩,⟨(1,7),582255731520⟩,⟨(3,4),581519880720⟩,⟨(3,6),581585621520⟩,⟨(4,5),581524795920⟩,⟨(4,7),582309261840⟩,⟨(5,6),581587710480⟩,⟨(6,7),582342685200⟩],[⟨[⟨(3,5),36344967696,3,5⟩,⟨(4,6),36344967696,4,6⟩],[⟨(3,5),(4,6),2,9305656472080⟩]⟩,⟨[⟨(3,7),36342878736,5,7⟩],[]⟩,⟨[⟨(5,7),36344967696,5,7⟩],[]⟩]⟩
private theorem ready718 : r718.valid (C28ChordBounds.chord 1329238137067089541512683829728641050)=true :=
  C28LongCover.complete r718 (C28ChordBounds.chord 1329238137067089541512683829728641050) (by decide +kernel) (C28LongCover.check_sound r718 (by decide +kernel))
theorem value718 : Target.{u} 8 21 4 1329238137067089541512683829728641050 1329258419940927791545916127116001790 :=
  C24LongNumeric.leaf r718 (by decide) (by decide) (by decide) ready718 (by decide +kernel) (by decide +kernel)
private abbrev r720 : Rule 8 :=
  C24Long8Cache15Imported% C26Long8Cache8 Erdos556External.TeamC26Long8.r358
private theorem ready720 : r720.valid (C28ChordBounds.chord 1329238137067089541494669293781254170)=true :=
  C24Long8Cache15Imported% C26Long8Cache8 Erdos556External.TeamC26Long8.ready358
theorem value720 : Target.{u} 8 21 4 1329238137067089541494669293781254170 1329258419631442781715562622187471358 :=
  C24LongNumeric.leaf r720 (by decide) (by decide) (by decide) ready720 (by decide +kernel) (by decide +kernel)
private def r721 : Rule 8 := ⟨1,36344967696,6,7754801,1,7,[⟨(1,4),581519872560⟩,⟨(1,5),581524595520⟩,⟨(1,7),559223830800⟩,⟨(3,4),581519880720⟩,⟨(3,5),581524726080⟩,⟨(3,7),559309804560⟩,⟨(4,5),581524795920⟩,⟨(5,6),581587710480⟩,⟨(6,7),582342685200⟩],[⟨[⟨(1,3),36344967696,1,3⟩,⟨(1,6),36344959536,3,6⟩],[⟨(1,3),(1,6),1,559303779648⟩]⟩,⟨[⟨(3,6),36344967696,3,6⟩,⟨(4,7),36344967696,4,7⟩],[⟨(3,6),(4,7),2,9321243554320⟩]⟩,⟨[⟨(4,6),36344967696,4,6⟩,⟨(5,7),36344967696,5,7⟩],[⟨(4,6),(5,7),2,9321531585040⟩]⟩]⟩
private theorem ready721 : r721.valid (C28ChordBounds.chord 1329238137067089541494670393292881946)=true :=
  C28LongCover.complete r721 (C28ChordBounds.chord 1329238137067089541494670393292881946) (by decide +kernel) (C28LongCover.check_sound r721 (by decide +kernel))
theorem value721 : Target.{u} 8 21 4 1329238137067089541494670393292881946 1329258419631442781715563721699099134 :=
  C24LongNumeric.leaf r721 (by decide) (by decide) (by decide) ready721 (by decide +kernel) (by decide +kernel)
private def r723 : Rule 8 := ⟨1,36344967696,6,7684897,1,7,[⟨(1,2),581519485200⟩,⟨(1,4),581519872560⟩,⟨(1,5),581524595520⟩,⟨(1,7),572968215360⟩,⟨(2,3),581519512080⟩,⟨(2,5),581524665360⟩,⟨(2,7),572968285200⟩,⟨(3,4),581519880720⟩,⟨(3,5),581524726080⟩,⟨(3,7),572968345920⟩,⟨(4,5),581524795920⟩,⟨(4,7),572968415760⟩],[⟨[⟨(1,3),36344967696,1,3⟩,⟨(2,4),36344967696,2,4⟩],[⟨(1,3),(2,4),2,9304319080720⟩]⟩,⟨[⟨(5,7),36344967696,5,7⟩],[]⟩]⟩
private theorem ready723 : r723.valid (C28ChordBounds.chord 1329238137376574551316014362506035226)=true :=
  C28LongCover.complete r723 (C28ChordBounds.chord 1329238137376574551316014362506035226) (by decide +kernel) (C28LongCover.check_sound r723 (by decide +kernel))
theorem value723 : Target.{u} 8 21 4 1329238137376574551316014362506035226 1329258419940927791536908927862833662 :=
  C24LongNumeric.leaf r723 (by decide) (by decide) (by decide) ready723 (by decide +kernel) (by decide +kernel)
private def r725 : Rule 8 := ⟨1,36344967696,5,414770,2,6,[⟨(2,3),581519512080⟩,⟨(2,6),580698673680⟩,⟨(3,4),581519880720⟩,⟨(4,5),581524795920⟩,⟨(5,6),581587710480⟩],[⟨[⟨(2,4),36344967696,2,4⟩,⟨(2,5),36344967696,2,5⟩,⟨(3,6),36344967696,3,6⟩],[⟨(2,4),(2,5),1,581525738544⟩,⟨(2,4),(3,6),2,9292804821520⟩,⟨(2,5),(3,6),2,9305638408720⟩]⟩,⟨[⟨(3,5),36344967696,3,5⟩,⟨(4,6),36344967696,4,6⟩],[⟨(3,5),(4,6),2,9305656472080⟩]⟩]⟩
private theorem ready725 : r725.valid (C28ChordBounds.chord 1329238137067089541530698090799169546)=true :=
  C28LongCover.complete r725 (C28ChordBounds.chord 1329238137067089541530698090799169546) (by decide +kernel) (C28LongCover.check_sound r725 (by decide +kernel))
theorem value725 : Target.{u} 8 21 4 1329238137067089541530698090799169546 1329258419940923069188440319282905582 :=
  C24LongNumeric.leaf r725 (by decide) (by decide) (by decide) ready725 (by decide +kernel) (by decide +kernel)
private def r728 : Rule 8 := ⟨1,36344967696,5,484674,2,7,[⟨(2,4),572962148880⟩,⟨(2,5),581486088720⟩,⟨(2,6),580698673680⟩,⟨(2,7),572361511440⟩,⟨(4,5),581524795920⟩,⟨(4,6),572462150160⟩,⟨(4,7),572968415760⟩,⟨(5,6),581587710480⟩,⟨(6,7),582342685200⟩],[⟨[⟨(5,7),36344967696,5,7⟩],[]⟩]⟩
private theorem ready728 : r728.valid (C28ChordBounds.chord 1329238137376574551370057558033432578)=true :=
  C28LongCover.complete r728 (C28ChordBounds.chord 1329238137376574551370057558033432578) (by decide +kernel) (C28LongCover.check_sound r728 (by decide +kernel))
theorem value728 : Target.{u} 8 21 4 1329238137376574551370057558033432586 1329258419940923069206454717792387566 :=
  C24LongNumeric.leaf r728 (by decide) (by decide) (by decide) ready728 (by decide +kernel) (by decide +kernel)
private def r729 : Rule 8 := ⟨2,36344967696,9,36344967696,0,8,[⟨(0,1),581519483280⟩,⟨(1,2),581519485200⟩,⟨(1,4),581519872560⟩,⟨(2,3),581519512080⟩,⟨(2,4),581518529040⟩,⟨(2,6),580698673680⟩,⟨(3,4),581519880720⟩,⟨(4,5),581524795920⟩,⟨(4,6),581586727440⟩,⟨(4,8),589574910480⟩,⟨(5,6),581587710480⟩,⟨(6,7),582342685200⟩,⟨(7,8),590395748880⟩],[⟨[⟨(0,2),36344967696,0,2⟩,⟨(1,3),36344967696,1,3⟩],[⟨(0,2),(1,3),2,9304312255120⟩]⟩,⟨[⟨(0,3),36344967696,0,3⟩],[]⟩,⟨[⟨(4,7),36344967696,4,7⟩,⟨(5,8),36344967696,5,8⟩],[⟨(4,7),(5,8),2,9506500391440⟩]⟩,⟨[⟨(5,7),36344967696,5,7⟩,⟨(6,8),36344967696,6,8⟩],[⟨(5,7),(6,8),2,9511093154320⟩]⟩]⟩
private theorem ready729 : r729.valid (C28ChordBounds.chord 1329238137067089541539705290053910538)=true :=
  C28LongCover.complete r729 (C28ChordBounds.chord 1329238137067089541539705290053910538) (by decide +kernel) (C28LongCover.check_sound r729 (by decide +kernel))
theorem value729 : Target.{u} 8 21 4 1329238137067089541539705290053910538 1329238137531317056361796534973235690 :=
  C24LongNumeric.leaf r729 (by decide) (by decide) (by decide) ready729 (by decide +kernel) (by decide +kernel)
private def r734 : Rule 8 := ⟨1,36344967696,6,6636321,1,6,[⟨(1,2),581519485200⟩,⟨(1,4),581519872560⟩,⟨(1,5),567776204400⟩,⟨(1,6),568388035440⟩,⟨(2,3),581519512080⟩,⟨(2,5),567865086480⟩,⟨(2,6),580698673680⟩,⟨(3,4),581519880720⟩,⟨(4,5),581524795920⟩,⟨(5,6),581587710480⟩],[⟨[⟨(1,3),36344967696,1,3⟩,⟨(2,4),36344967696,2,4⟩],[⟨(1,3),(2,4),2,9304319080720⟩]⟩,⟨[⟨(3,5),36344967696,3,5⟩,⟨(4,6),36344967696,4,6⟩],[⟨(3,5),(4,6),2,9305656472080⟩]⟩,⟨[⟨(3,6),36344967696,3,6⟩],[]⟩]⟩
private theorem ready734 : r734.valid (C28ChordBounds.chord 1329238137067094263897180960444383370)=true :=
  C28LongCover.complete r734 (C28ChordBounds.chord 1329238137067094263897180960444383370) (by decide +kernel) (C28LongCover.check_sound r734 (by decide +kernel))
theorem value734 : Target.{u} 8 21 4 1329238137067094263897180960444383370 1329258419940927791572937587437601262 :=
  C24LongNumeric.leaf r734 (by decide) (by decide) (by decide) ready734 (by decide +kernel) (by decide +kernel)
private def r736 : Rule 8 := ⟨1,36344967696,6,6636321,1,6,[⟨(1,2),581519485200⟩,⟨(1,4),581519872560⟩,⟨(2,3),581519512080⟩,⟨(2,5),581524665360⟩,⟨(2,6),580698673680⟩,⟨(3,4),581519880720⟩,⟨(4,5),581524795920⟩,⟨(5,6),581587710480⟩],[⟨[⟨(1,3),36344967696,1,3⟩,⟨(2,4),36344967696,2,4⟩],[⟨(1,3),(2,4),2,9304319080720⟩]⟩,⟨[⟨(1,5),36344959536,3,5⟩,⟨(1,6),36344959536,3,6⟩],[⟨(1,5),(1,6),1,581600629808⟩]⟩,⟨[⟨(3,5),36344967696,3,5⟩,⟨(3,6),36344967696,3,6⟩],[⟨(3,5),(3,6),1,581602726928⟩]⟩,⟨[⟨(4,6),36344967696,4,6⟩],[]⟩]⟩
private theorem ready736 : r736.valid (C28ChordBounds.chord 1329238137067089541530698090800218122)=true :=
  C28LongCover.complete r736 (C28ChordBounds.chord 1329238137067089541530698090800218122) (by decide +kernel) (C28LongCover.check_sound r736 (by decide +kernel))
theorem value736 : Target.{u} 8 21 4 1329238137067089541530698090800218122 1329258419940927791572937587438649838 :=
  C24LongNumeric.leaf r736 (by decide) (by decide) (by decide) ready736 (by decide +kernel) (by decide +kernel)
end Erdos556External.TeamC24Long8
