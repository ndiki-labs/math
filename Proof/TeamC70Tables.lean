module
import all TeamC70Rows
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private adaptive profile for the half-length 35. -/
namespace Erdos556External.TeamC70Tables

open Erdos556External.Even47Numerics (order pairs)
open Erdos556External.TeamC70Rows
open Erdos556External.EvenAdaptiveDetourNumbers (detour)
open Erdos556External.EvenDepartureSpan (Enough)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

def values (s : Nat) : Nat :=
  if s<139 then
    if s<69 then
      if s<34 then
        if s<17 then
          if s<8 then
            if s<4 then
              if s<2 then
                0
              else
                1+2*(s-2)
            else
              if s<6 then
                6+4*(s-4)
              else
                15+6*(s-6)
          else
            if s<12 then
              if s<10 then
                28+8*(s-8)
              else
                45+10*(s-10)
            else
              if s<14 then
                66+12*(s-12)
              else
                if s<15 then
                  91
                else
                  105+15*(s-15)
        else
          if s<25 then
            if s<21 then
              if s<19 then
                136+17*(s-17)
              else
                171+19*(s-19)
            else
              if s<23 then
                210+21*(s-21)
              else
                253+23*(s-23)
          else
            if s<29 then
              if s<27 then
                300+25*(s-25)
              else
                351+27*(s-27)
            else
              if s<31 then
                406+29*(s-29)
              else
                if s<32 then
                  465
                else
                  496+32*(s-32)
      else
        if s<51 then
          if s<42 then
            if s<38 then
              if s<36 then
                561+34*(s-34)
              else
                630+36*(s-36)
            else
              if s<40 then
                703+38*(s-38)
              else
                780+40*(s-40)
          else
            if s<46 then
              if s<44 then
                861+42*(s-42)
              else
                946+44*(s-44)
            else
              if s<48 then
                1035+46*(s-46)
              else
                if s<49 then
                  1128
                else
                  1176+49*(s-49)
        else
          if s<60 then
            if s<55 then
              if s<53 then
                1275+51*(s-51)
              else
                1378+53*(s-53)
            else
              if s<57 then
                1485+55*(s-55)
              else
                if s<58 then
                  1596
                else
                  1653+58*(s-58)
          else
            if s<64 then
              if s<62 then
                1770+60*(s-60)
              else
                1891+62*(s-62)
            else
              if s<66 then
                2016+64*(s-64)
              else
                if s<67 then
                  2145
                else
                  2211+67*(s-67)
    else
      if s<104 then
        if s<86 then
          if s<77 then
            if s<73 then
              if s<71 then
                2346+1*(s-69)
              else
                2349+3*(s-71)
            else
              if s<75 then
                2356+5*(s-73)
              else
                2367+7*(s-75)
          else
            if s<81 then
              if s<79 then
                2382+9*(s-77)
              else
                2401+11*(s-79)
            else
              if s<83 then
                2424+13*(s-81)
              else
                if s<84 then
                  2451
                else
                  2466+16*(s-84)
        else
          if s<95 then
            if s<90 then
              if s<88 then
                2499+18*(s-86)
              else
                2536+20*(s-88)
            else
              if s<92 then
                2577+22*(s-90)
              else
                if s<93 then
                  2622
                else
                  2646+25*(s-93)
          else
            if s<99 then
              if s<97 then
                2697+27*(s-95)
              else
                2752+29*(s-97)
            else
              if s<101 then
                2811+31*(s-99)
              else
                if s<102 then
                  2874
                else
                  2907+34*(s-102)
      else
        if s<121 then
          if s<112 then
            if s<108 then
              if s<106 then
                2976+36*(s-104)
              else
                3049+38*(s-106)
            else
              if s<110 then
                3126+40*(s-108)
              else
                3207+42*(s-110)
          else
            if s<116 then
              if s<114 then
                3292+44*(s-112)
              else
                3381+46*(s-114)
            else
              if s<118 then
                3474+48*(s-116)
              else
                if s<119 then
                  3571
                else
                  3621+51*(s-119)
        else
          if s<130 then
            if s<125 then
              if s<123 then
                3724+53*(s-121)
              else
                3831+55*(s-123)
            else
              if s<127 then
                3942+57*(s-125)
              else
                if s<128 then
                  4057
                else
                  4116+60*(s-128)
          else
            if s<134 then
              if s<132 then
                4237+62*(s-130)
              else
                4362+64*(s-132)
            else
              if s<136 then
                4491+66*(s-134)
              else
                if s<137 then
                  4624
                else
                  4692+69*(s-137)
  else
    if s<208 then
      if s<173 then
        if s<156 then
          if s<147 then
            if s<143 then
              if s<141 then
                4762+56*(s-139)
              else
                4861+43*(s-141)
            else
              4947+43*(s-143)
          else
            if s<151 then
              if s<149 then
                5119+43*(s-147)
              else
                5205+44*(s-149)
            else
              5293+44*(s-151)
        else
          if s<164 then
            if s<160 then
              5513+45*(s-156)
            else
              5693+46*(s-160)
          else
            if s<168 then
              5877+47*(s-164)
            else
              6065+48*(s-168)
      else
        if s<190 then
          if s<181 then
            if s<177 then
              6306+49*(s-173)
            else
              if s<179 then
                6503+50*(s-177)
              else
                6604+51*(s-179)
          else
            if s<185 then
              6706+52*(s-181)
            else
              if s<187 then
                6914+53*(s-185)
              else
                if s<188 then
                  7020
                else
                  7072+53*(s-188)
        else
          if s<199 then
            if s<194 then
              if s<192 then
                7178+53*(s-190)
              else
                7284+54*(s-192)
            else
              if s<196 then
                7392+54*(s-194)
              else
                7500+55*(s-196)
          else
            if s<203 then
              if s<201 then
                7665+55*(s-199)
              else
                7776+56*(s-201)
            else
              if s<205 then
                7888+56*(s-203)
              else
                8001+57*(s-205)
    else
      if s<243 then
        if s<225 then
          if s<216 then
            if s<212 then
              8172+58*(s-208)
            else
              8404+59*(s-212)
          else
            if s<220 then
              8640+60*(s-216)
            else
              8880+61*(s-220)
        else
          if s<234 then
            if s<229 then
              9186+62*(s-225)
            else
              if s<231 then
                9435+63*(s-229)
              else
                if s<232 then
                  9561
                else
                  9624+64*(s-232)
          else
            if s<238 then
              if s<236 then
                9752+64*(s-234)
              else
                9880+65*(s-236)
            else
              if s<240 then
                10010+65*(s-238)
              else
                10140+66*(s-240)
      else
        if s<260 then
          if s<251 then
            if s<247 then
              if s<245 then
                10338+66*(s-243)
              else
                10471+67*(s-245)
            else
              if s<249 then
                10605+67*(s-247)
              else
                10740+68*(s-249)
          else
            if s<255 then
              if s<253 then
                10876+68*(s-251)
              else
                11013+69*(s-253)
            else
              if s<257 then
                11151+69*(s-255)
              else
                11290+70*(s-257)
        else
          if s<269 then
            if s<264 then
              11500+71*(s-260)
            else
              11784+72*(s-264)
          else
            if s<273 then
              12145+73*(s-269)
            else
              if s<275 then
                12438+74*(s-273)
              else
                if s<276 then
                  12586
                else
                  12660+75*(s-276)

def degrees (s : Nat) : Nat :=
  if s<139 then
    0
  else
    if s<208 then
      if s<173 then
        if s<156 then
          if s<147 then
            if s<143 then
              if s<141 then
                0+52*(s-139)
              else
                44
            else
              44
          else
            if s<151 then
              if s<149 then
                44
              else
                44+1*(s-149)
            else
              45
        else
          if s<164 then
            if s<160 then
              if s<158 then
                45+1*(s-156)
              else
                46
            else
              if s<162 then
                46+1*(s-160)
              else
                47
          else
            if s<168 then
              if s<166 then
                47+1*(s-164)
              else
                48
            else
              if s<170 then
                48+1*(s-168)
              else
                49
      else
        if s<190 then
          if s<181 then
            if s<177 then
              50
            else
              if s<179 then
                51
              else
                52
          else
            if s<185 then
              if s<183 then
                52+1*(s-181)
              else
                53
            else
              if s<187 then
                53+1*(s-185)
              else
                if s<188 then
                  54
                else
                  53+1*(s-188)
        else
          if s<199 then
            if s<194 then
              if s<192 then
                54
              else
                54+1*(s-192)
            else
              if s<196 then
                55
              else
                if s<197 then
                  55
                else
                  56
          else
            if s<203 then
              if s<201 then
                56
              else
                57
            else
              if s<205 then
                57
              else
                58
    else
      if s<243 then
        if s<225 then
          if s<216 then
            if s<212 then
              if s<210 then
                58+1*(s-208)
              else
                59
            else
              if s<214 then
                59+1*(s-212)
              else
                60
          else
            if s<220 then
              if s<218 then
                60+1*(s-216)
              else
                61
            else
              if s<222 then
                61+1*(s-220)
              else
                62
        else
          if s<234 then
            if s<229 then
              63
            else
              if s<231 then
                64
              else
                if s<232 then
                  64
                else
                  64+1*(s-232)
          else
            if s<238 then
              if s<236 then
                65
              else
                65+1*(s-236)
            else
              if s<240 then
                66
              else
                if s<241 then
                  66
                else
                  67
      else
        if s<260 then
          if s<251 then
            if s<247 then
              if s<245 then
                67
              else
                68
            else
              if s<249 then
                68
              else
                69
          else
            if s<255 then
              if s<253 then
                69
              else
                70
            else
              if s<257 then
                70
              else
                71
        else
          if s<269 then
            if s<264 then
              if s<262 then
                71+1*(s-260)
              else
                72
            else
              if s<266 then
                72+1*(s-264)
              else
                73
          else
            if s<273 then
              74
            else
              if s<275 then
                75
              else
                if s<276 then
                  75
                else
                  75+1*(s-276)

def links (s : Nat) : Nat :=
  if s<139 then
    0
  else
    if s<208 then
      if s<173 then
        if s<156 then
          if s<147 then
            if s<143 then
              if s<141 then
                0+18*(s-139)
              else
                18
            else
              if s<145 then
                20
              else
                22+2*(s-145)
          else
            if s<151 then
              if s<149 then
                24
              else
                25-1*(s-149)
            else
              if s<153 then
                24
              else
                if s<154 then
                  25
                else
                  26
        else
          if s<164 then
            if s<160 then
              if s<158 then
                26-1*(s-156)
              else
                26
            else
              if s<162 then
                26-1*(s-160)
              else
                26
          else
            if s<168 then
              if s<166 then
                26-1*(s-164)
              else
                26
            else
              if s<170 then
                26-1*(s-168)
              else
                26
      else
        if s<190 then
          if s<181 then
            if s<177 then
              if s<175 then
                25+1*(s-173)
              else
                26
            else
              if s<179 then
                25+1*(s-177)
              else
                24
          else
            if s<185 then
              if s<183 then
                25-1*(s-181)
              else
                24
            else
              if s<187 then
                25-1*(s-185)
              else
                if s<188 then
                  24
                else
                  26-1*(s-188)
        else
          if s<199 then
            if s<194 then
              if s<192 then
                26
              else
                26-1*(s-192)
            else
              if s<196 then
                26
              else
                if s<197 then
                  26
                else
                  25+1*(s-197)
          else
            if s<203 then
              if s<201 then
                26
              else
                25+1*(s-201)
            else
              if s<205 then
                26
              else
                if s<206 then
                  25
                else
                  26
    else
      if s<243 then
        if s<225 then
          if s<216 then
            if s<212 then
              if s<210 then
                26-1*(s-208)
              else
                26
            else
              if s<214 then
                26-1*(s-212)
              else
                26
          else
            if s<220 then
              if s<218 then
                26-1*(s-216)
              else
                26
            else
              if s<222 then
                26-1*(s-220)
              else
                26
        else
          if s<234 then
            if s<229 then
              if s<227 then
                25+1*(s-225)
              else
                26
            else
              if s<231 then
                25+1*(s-229)
              else
                if s<232 then
                  26
                else
                  26-1*(s-232)
          else
            if s<238 then
              if s<236 then
                26
              else
                26-1*(s-236)
            else
              if s<240 then
                26
              else
                if s<241 then
                  26
                else
                  25+1*(s-241)
      else
        if s<260 then
          if s<251 then
            if s<247 then
              if s<245 then
                26
              else
                25+1*(s-245)
            else
              if s<249 then
                26
              else
                25+1*(s-249)
          else
            if s<255 then
              if s<253 then
                26
              else
                25+1*(s-253)
            else
              if s<257 then
                26
              else
                if s<258 then
                  25
                else
                  26
        else
          if s<269 then
            if s<264 then
              if s<262 then
                26-1*(s-260)
              else
                26
            else
              if s<266 then
                26-1*(s-264)
              else
                26
          else
            if s<273 then
              if s<271 then
                25+1*(s-269)
              else
                26
            else
              if s<275 then
                25+1*(s-273)
              else
                if s<276 then
                  26
                else
                  26-1*(s-276)

def widths (s p : Nat) : Nat :=
  match (List.range (p-8)).find? (fun j => !(detour s (degrees s) p (7+j))) with
  | some j => 8+j
  | none => max 8 p

def thresholds (s p : Nat) : Nat :=
  let width := widths s p
  match (List.range 20).find? (fun j => decide (Enough p width (6+j))) with
  | some j => 7+j
  | none => 0

def evidence (s t a : Nat) : Option TeamC70CutCheck.Certificate :=
  match s,t,a with
  | 140,16,71 => some ⟨false,false,28⟩
  | 140,17,71 => some ⟨false,false,29⟩
  | 140,17,72 => some ⟨false,true,83⟩
  | 140,17,73 => some ⟨false,true,139⟩
  | 141,17,71 => some ⟨false,false,4⟩
  | 146,23,73 => some ⟨false,false,22⟩
  | 178,25,72 => some ⟨false,false,1⟩
  | 178,25,73 => some ⟨false,false,11⟩
  | 181,24,73 => some ⟨false,false,7⟩
  | 185,23,70 => some ⟨false,false,8⟩
  | 185,23,71 => some ⟨false,false,9⟩
  | 185,23,72 => some ⟨false,false,12⟩
  | 185,24,71 => some ⟨false,true,55⟩
  | 185,24,72 => some ⟨false,true,57⟩
  | 185,24,73 => some ⟨false,true,61⟩
  | 185,24,74 => some ⟨false,true,67⟩
  | 186,23,71 => some ⟨false,false,25⟩
  | 186,23,72 => some ⟨false,false,27⟩
  | 186,23,73 => some ⟨false,false,31⟩
  | 187,23,72 => some ⟨false,false,43⟩
  | 187,23,73 => some ⟨false,false,46⟩
  | 188,22,72 => some ⟨false,false,13⟩
  | 188,23,73 => some ⟨false,true,63⟩
  | 188,24,72 => some ⟨false,false,25⟩
  | 188,24,73 => some ⟨false,false,41⟩
  | 188,24,74 => some ⟨false,true,113⟩
  | 188,25,71 => some ⟨false,false,16⟩
  | 188,25,72 => some ⟨false,true,44⟩
  | 188,25,73 => some ⟨false,true,73⟩
  | 188,25,74 => some ⟨false,true,90⟩
  | 188,25,75 => some ⟨false,true,163⟩
  | 189,24,72 => some ⟨false,false,15⟩
  | 189,24,73 => some ⟨false,false,44⟩
  | 189,24,75 => some ⟨false,true,134⟩
  | 190,24,72 => some ⟨false,false,5⟩
  | 190,24,73 => some ⟨false,false,34⟩
  | 190,24,74 => some ⟨false,true,64⟩
  | 190,25,72 => some ⟨false,false,24⟩
  | 190,25,73 => some ⟨false,true,53⟩
  | 190,25,74 => some ⟨false,true,83⟩
  | 190,25,75 => some ⟨false,true,114⟩
  | 191,24,73 => some ⟨false,false,24⟩
  | 191,25,72 => some ⟨false,false,14⟩
  | 191,25,73 => some ⟨false,false,43⟩
  | 191,25,74 => some ⟨false,true,73⟩
  | 192,24,73 => some ⟨false,false,14⟩
  | 192,25,72 => some ⟨false,false,4⟩
  | 192,25,73 => some ⟨false,false,33⟩
  | 192,25,74 => some ⟨false,true,63⟩
  | 193,24,73 => some ⟨false,false,3⟩
  | 194,25,73 => some ⟨false,false,11⟩
  | 194,25,74 => some ⟨false,false,41⟩
  | 195,25,73 => some ⟨false,false,0⟩
  | _,_,_ => none

end Erdos556External.TeamC70Tables
