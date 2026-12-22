module
import all TeamC68Rows
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private adaptive profile for the half-length 34. -/
namespace Erdos556External.TeamC68Tables

open Erdos556External.Even47Numerics (order pairs)
open Erdos556External.TeamC68Rows
open Erdos556External.EvenAdaptiveDetourNumbers (detour)
open Erdos556External.EvenDepartureSpan (Enough)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

def values (s : Nat) : Nat :=
  if s<135 then
    if s<67 then
      if s<33 then
        if s<16 then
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
                91+14*(s-14)
        else
          if s<24 then
            if s<20 then
              if s<18 then
                120+16*(s-16)
              else
                153+18*(s-18)
            else
              if s<22 then
                190+20*(s-20)
              else
                231+22*(s-22)
          else
            if s<28 then
              if s<26 then
                276+24*(s-24)
              else
                325+26*(s-26)
            else
              if s<30 then
                378+28*(s-28)
              else
                if s<31 then
                  435
                else
                  465+31*(s-31)
      else
        if s<50 then
          if s<41 then
            if s<37 then
              if s<35 then
                528+33*(s-33)
              else
                595+35*(s-35)
            else
              if s<39 then
                666+37*(s-37)
              else
                741+39*(s-39)
          else
            if s<45 then
              if s<43 then
                820+41*(s-41)
              else
                903+43*(s-43)
            else
              if s<47 then
                990+45*(s-45)
              else
                if s<48 then
                  1081
                else
                  1128+48*(s-48)
        else
          if s<58 then
            if s<54 then
              if s<52 then
                1225+50*(s-50)
              else
                1326+52*(s-52)
            else
              if s<56 then
                1431+54*(s-54)
              else
                1540+56*(s-56)
          else
            if s<62 then
              if s<60 then
                1653+58*(s-58)
              else
                1770+60*(s-60)
            else
              if s<64 then
                1891+62*(s-62)
              else
                if s<65 then
                  2016
                else
                  2080+65*(s-65)
    else
      if s<101 then
        if s<84 then
          if s<75 then
            if s<71 then
              if s<69 then
                2211+1*(s-67)
              else
                2214+3*(s-69)
            else
              if s<73 then
                2221+5*(s-71)
              else
                2232+7*(s-73)
          else
            if s<79 then
              if s<77 then
                2247+9*(s-75)
              else
                2266+11*(s-77)
            else
              if s<81 then
                2289+13*(s-79)
              else
                if s<82 then
                  2316
                else
                  2331+16*(s-82)
        else
          if s<92 then
            if s<88 then
              if s<86 then
                2364+18*(s-84)
              else
                2401+20*(s-86)
            else
              if s<90 then
                2442+22*(s-88)
              else
                2487+24*(s-90)
          else
            if s<96 then
              if s<94 then
                2536+26*(s-92)
              else
                2589+28*(s-94)
            else
              if s<98 then
                2646+30*(s-96)
              else
                if s<99 then
                  2707
                else
                  2739+33*(s-99)
      else
        if s<118 then
          if s<109 then
            if s<105 then
              if s<103 then
                2806+35*(s-101)
              else
                2877+37*(s-103)
            else
              if s<107 then
                2952+39*(s-105)
              else
                3031+41*(s-107)
          else
            if s<113 then
              if s<111 then
                3114+43*(s-109)
              else
                3201+45*(s-111)
            else
              if s<115 then
                3292+47*(s-113)
              else
                if s<116 then
                  3387
                else
                  3436+50*(s-116)
        else
          if s<126 then
            if s<122 then
              if s<120 then
                3537+52*(s-118)
              else
                3642+54*(s-120)
            else
              if s<124 then
                3751+56*(s-122)
              else
                3864+58*(s-124)
          else
            if s<130 then
              if s<128 then
                3981+60*(s-126)
              else
                4102+62*(s-128)
            else
              if s<132 then
                4227+64*(s-130)
              else
                if s<133 then
                  4356
                else
                  4422+33*(s-133)
  else
    if s<202 then
      if s<168 then
        if s<151 then
          if s<143 then
            if s<139 then
              4490+42*(s-135)
            else
              if s<141 then
                4657+41*(s-139)
              else
                4739+42*(s-141)
          else
            if s<147 then
              4823+42*(s-143)
            else
              4992+43*(s-147)
        else
          if s<159 then
            if s<155 then
              if s<153 then
                5164+43*(s-151)
              else
                5251+44*(s-153)
            else
              if s<157 then
                5339+44*(s-155)
              else
                5428+45*(s-157)
          else
            if s<163 then
              if s<161 then
                5518+45*(s-159)
              else
                5609+46*(s-161)
            else
              if s<165 then
                5701+46*(s-163)
              else
                5794+47*(s-165)
      else
        if s<185 then
          if s<176 then
            if s<172 then
              5935+48*(s-168)
            else
              if s<174 then
                6128+49*(s-172)
              else
                6227+50*(s-174)
          else
            if s<180 then
              6327+51*(s-176)
            else
              6530+51*(s-180)
        else
          if s<193 then
            if s<189 then
              6786+52*(s-185)
            else
              6995+53*(s-189)
          else
            if s<197 then
              7208+54*(s-193)
            else
              if s<199 then
                7425+55*(s-197)
              else
                if s<200 then
                  7535
                else
                  7590+56*(s-200)
    else
      if s<236 then
        if s<219 then
          if s<210 then
            if s<206 then
              if s<204 then
                7702+56*(s-202)
              else
                7814+57*(s-204)
            else
              if s<208 then
                7928+57*(s-206)
              else
                8042+58*(s-208)
          else
            if s<214 then
              if s<212 then
                8158+58*(s-210)
              else
                8274+59*(s-212)
            else
              if s<216 then
                8392+59*(s-214)
              else
                8510+60*(s-216)
        else
          if s<227 then
            if s<223 then
              if s<221 then
                8690+60*(s-219)
              else
                8811+61*(s-221)
            else
              if s<225 then
                8933+61*(s-223)
              else
                9056+62*(s-225)
          else
            if s<231 then
              if s<229 then
                9180+62*(s-227)
              else
                9305+63*(s-229)
            else
              if s<233 then
                9431+63*(s-231)
              else
                9558+64*(s-233)
      else
        if s<253 then
          if s<244 then
            if s<240 then
              9750+65*(s-236)
            else
              10010+66*(s-240)
          else
            if s<248 then
              10274+67*(s-244)
            else
              10542+68*(s-248)
        else
          if s<261 then
            if s<257 then
              10883+69*(s-253)
            else
              11160+70*(s-257)
          else
            if s<265 then
              11441+71*(s-261)
            else
              if s<267 then
                11726+72*(s-265)
              else
                if s<268 then
                  11870
                else
                  11942+73*(s-268)

def degrees (s : Nat) : Nat :=
  if s<135 then
    0
  else
    if s<202 then
      if s<168 then
        if s<151 then
          if s<143 then
            if s<139 then
              if s<137 then
                0+43*(s-135)
              else
                43
            else
              if s<141 then
                42
              else
                42+1*(s-141)
          else
            if s<147 then
              43
            else
              44
        else
          if s<159 then
            if s<155 then
              if s<153 then
                44
              else
                45
            else
              if s<157 then
                45
              else
                46
          else
            if s<163 then
              if s<161 then
                46
              else
                47
            else
              if s<165 then
                47
              else
                48
      else
        if s<185 then
          if s<176 then
            if s<172 then
              if s<170 then
                48+1*(s-168)
              else
                49
            else
              if s<174 then
                50
              else
                51
          else
            if s<180 then
              if s<178 then
                51+1*(s-176)
              else
                52
            else
              if s<182 then
                51+1*(s-180)
              else
                52
        else
          if s<193 then
            if s<189 then
              53
            else
              54
          else
            if s<197 then
              55
            else
              if s<199 then
                56
              else
                if s<200 then
                  56
                else
                  56+1*(s-200)
    else
      if s<236 then
        if s<219 then
          if s<210 then
            if s<206 then
              if s<204 then
                57
              else
                57+1*(s-204)
            else
              if s<208 then
                58
              else
                58+1*(s-208)
          else
            if s<214 then
              if s<212 then
                59
              else
                59+1*(s-212)
            else
              if s<216 then
                60
              else
                if s<217 then
                  60
                else
                  61
        else
          if s<227 then
            if s<223 then
              if s<221 then
                61
              else
                62
            else
              if s<225 then
                62
              else
                63
          else
            if s<231 then
              if s<229 then
                63
              else
                64
            else
              if s<233 then
                64
              else
                65
      else
        if s<253 then
          if s<244 then
            if s<240 then
              if s<238 then
                65+1*(s-236)
              else
                66
            else
              if s<242 then
                66+1*(s-240)
              else
                67
          else
            if s<248 then
              if s<246 then
                67+1*(s-244)
              else
                68
            else
              if s<250 then
                68+1*(s-248)
              else
                69
        else
          if s<261 then
            if s<257 then
              70
            else
              71
          else
            if s<265 then
              72
            else
              if s<267 then
                73
              else
                if s<268 then
                  73
                else
                  73+1*(s-268)

def links (s : Nat) : Nat :=
  if s<135 then
    0
  else
    if s<202 then
      if s<168 then
        if s<151 then
          if s<143 then
            if s<139 then
              if s<137 then
                0+18*(s-135)
              else
                18
            else
              if s<141 then
                22+2*(s-139)
              else
                24-2*(s-141)
          else
            if s<147 then
              if s<145 then
                22+2*(s-143)
              else
                24+2*(s-145)
            else
              if s<149 then
                22+2*(s-147)
              else
                24+2*(s-149)
        else
          if s<159 then
            if s<155 then
              if s<153 then
                26
              else
                24+2*(s-153)
            else
              if s<157 then
                26
              else
                24+2*(s-157)
          else
            if s<163 then
              if s<161 then
                26
              else
                24+2*(s-161)
            else
              if s<165 then
                26
              else
                if s<166 then
                  24
                else
                  26
      else
        if s<185 then
          if s<176 then
            if s<172 then
              if s<170 then
                26-2*(s-168)
              else
                26
            else
              if s<174 then
                24
              else
                22
          else
            if s<180 then
              if s<178 then
                24-2*(s-176)
              else
                22
            else
              if s<182 then
                26-2*(s-180)
              else
                26
        else
          if s<193 then
            if s<189 then
              if s<187 then
                24+2*(s-185)
              else
                26
            else
              if s<191 then
                24+2*(s-189)
              else
                26
          else
            if s<197 then
              if s<195 then
                24+2*(s-193)
              else
                26
            else
              if s<199 then
                24+2*(s-197)
              else
                if s<200 then
                  26
                else
                  26-2*(s-200)
    else
      if s<236 then
        if s<219 then
          if s<210 then
            if s<206 then
              if s<204 then
                26
              else
                26-2*(s-204)
            else
              if s<208 then
                26
              else
                26-2*(s-208)
          else
            if s<214 then
              if s<212 then
                26
              else
                26-2*(s-212)
            else
              if s<216 then
                26
              else
                if s<217 then
                  26
                else
                  24+2*(s-217)
        else
          if s<227 then
            if s<223 then
              if s<221 then
                26
              else
                24+2*(s-221)
            else
              if s<225 then
                26
              else
                24+2*(s-225)
          else
            if s<231 then
              if s<229 then
                26
              else
                24+2*(s-229)
            else
              if s<233 then
                26
              else
                if s<234 then
                  24
                else
                  26
      else
        if s<253 then
          if s<244 then
            if s<240 then
              if s<238 then
                26-2*(s-236)
              else
                26
            else
              if s<242 then
                26-2*(s-240)
              else
                26
          else
            if s<248 then
              if s<246 then
                26-2*(s-244)
              else
                26
            else
              if s<250 then
                26-2*(s-248)
              else
                26
        else
          if s<261 then
            if s<257 then
              if s<255 then
                24+2*(s-253)
              else
                26
            else
              if s<259 then
                24+2*(s-257)
              else
                26
          else
            if s<265 then
              if s<263 then
                24+2*(s-261)
              else
                26
            else
              if s<267 then
                24+2*(s-265)
              else
                if s<268 then
                  26
                else
                  26-2*(s-268)

def widths (s p : Nat) : Nat :=
  match (List.range (p-8)).find? (fun j => !(detour s (degrees s) p (7+j))) with
  | some j => 8+j
  | none => max 8 p

def thresholds (s p : Nat) : Nat :=
  let width := widths s p
  match (List.range 20).find? (fun j => decide (Enough p width (6+j))) with
  | some j => 7+j
  | none => 0

def evidence (s t a : Nat) : Option TeamC68CutCheck.Certificate :=
  match s,t,a with
  | 136,15,69 => some (.old ⟨false, false, 39⟩)
  | 136,15,70 => some (.anchor false 1 93)
  | 136,16,69 => some (.old ⟨false, true, 40⟩)
  | 136,16,70 => some (.anchor false 1 93)
  | 136,16,71 => some (.anchor false 2 148)
  | 136,17,69 => some (.anchor false 1 41)
  | 136,17,70 => some (.anchor false 1 93)
  | 136,17,71 => some (.anchor false 2 147)
  | 136,17,72 => some (.anchor false 3 203)
  | 136,17,73 => some (.crossing)
  | 137,16,69 => some (.old ⟨false, false, 15⟩)
  | 137,17,69 => some (.old ⟨false, false, 17⟩)
  | 137,17,70 => some (.anchor false 1 68)
  | 139,19,70 => some (.old ⟨false, false, 28⟩)
  | 139,20,70 => some (.old ⟨false, false, 31⟩)
  | 139,20,71 => some (.anchor false 1 79)
  | 139,21,70 => some (.old ⟨false, false, 34⟩)
  | 139,21,71 => some (.anchor false 1 81)
  | 139,21,72 => some (.anchor false 1 130)
  | 140,20,70 => some (.old ⟨false, false, 13⟩)
  | 140,21,70 => some (.old ⟨false, false, 17⟩)
  | 140,21,71 => some (.anchor false 1 63)
  | 140,22,70 => some (.old ⟨false, false, 21⟩)
  | 140,22,71 => some (.anchor false 1 66)
  | 140,22,72 => some (.anchor false 1 113)
  | 140,23,70 => some (.old ⟨false, false, 25⟩)
  | 140,23,71 => some (.anchor false 1 69)
  | 140,23,72 => some (.anchor false 1 115)
  | 140,23,73 => some (.anchor false 1 163)
  | 140,23,74 => some (.anchor false 2 213)
  | 141,21,70 => some (.old ⟨false, false, 1⟩)
  | 141,22,70 => some (.old ⟨false, false, 6⟩)
  | 141,22,71 => some (.anchor false 1 50)
  | 141,23,70 => some (.old ⟨false, false, 11⟩)
  | 141,23,71 => some (.anchor false 1 54)
  | 141,23,72 => some (.anchor false 1 99)
  | 141,23,73 => some (.anchor false 1 146)
  | 144,23,71 => some (.old ⟨false, false, 12⟩)
  | 146,25,71 => some (.old ⟨false, false, 7⟩)
  | 146,25,72 => some (.anchor false 1 45)
  | 168,25,71 => some (.old ⟨false, false, 0⟩)
  | 170,25,70 => some (.old ⟨false, false, 5⟩)
  | 170,25,71 => some (.old ⟨false, false, 17⟩)
  | 170,25,72 => some (.old ⟨false, false, 31⟩)
  | 171,25,68 => some (.old ⟨false, false, 0⟩)
  | 171,25,69 => some (.old ⟨false, false, 7⟩)
  | 171,25,70 => some (.old ⟨false, false, 16⟩)
  | 171,25,71 => some (.old ⟨false, false, 27⟩)
  | 171,25,72 => some (.old ⟨false, false, 40⟩)
  | 180,22,69 => some (.old ⟨false, false, 6⟩)
  | 180,22,70 => some (.old ⟨false, false, 9⟩)
  | 180,23,69 => some (.old ⟨false, false, 17⟩)
  | 180,23,70 => some (.old ⟨false, true, 53⟩)
  | 180,23,71 => some (.old ⟨false, true, 57⟩)
  | 180,24,68 => some (.old ⟨false, false, 3⟩)
  | 180,24,69 => some (.old ⟨false, true, 29⟩)
  | 180,24,70 => some (.old ⟨false, true, 63⟩)
  | 180,24,71 => some (.old ⟨false, true, 100⟩)
  | 180,24,72 => some (.old ⟨false, true, 105⟩)
  | 180,25,68 => some (.old ⟨false, true, 21⟩)
  | 180,25,69 => some (.old ⟨false, true, 47⟩)
  | 180,25,70 => some (.old ⟨false, true, 74⟩)
  | 180,25,71 => some (.anchor false 1 109)
  | 180,25,72 => some (.anchor false 2 147)
  | 180,25,73 => some (.old ⟨false, true, 153⟩)
  | 181,22,70 => some (.old ⟨false, false, 24⟩)
  | 181,23,69 => some (.old ⟨false, false, 1⟩)
  | 181,23,70 => some (.old ⟨false, false, 35⟩)
  | 181,23,71 => some (.old ⟨false, true, 72⟩)
  | 181,23,72 => some (.old ⟨false, true, 77⟩)
  | 182,22,70 => some (.old ⟨false, false, 6⟩)
  | 182,22,71 => some (.old ⟨false, false, 43⟩)
  | 182,23,70 => some (.old ⟨false, false, 19⟩)
  | 182,23,71 => some (.old ⟨false, true, 54⟩)
  | 182,23,72 => some (.old ⟨false, true, 92⟩)
  | 182,24,69 => some (.old ⟨false, false, 11⟩)
  | 182,24,70 => some (.old ⟨false, false, 38⟩)
  | 182,24,71 => some (.old ⟨false, true, 66⟩)
  | 182,24,72 => some (.old ⟨false, true, 102⟩)
  | 182,24,73 => some (.old ⟨false, true, 141⟩)
  | 182,25,68 => some (.old ⟨false, false, 2⟩)
  | 182,25,69 => some (.old ⟨false, true, 29⟩)
  | 182,25,70 => some (.old ⟨false, true, 56⟩)
  | 182,25,71 => some (.old ⟨false, true, 84⟩)
  | 182,25,72 => some (.old ⟨false, true, 113⟩)
  | 182,25,73 => some (.old ⟨false, true, 150⟩)
  | 182,25,74 => some (.anchor false 1 190)
  | 183,23,70 => some (.old ⟨false, false, 10⟩)
  | 183,23,71 => some (.old ⟨false, false, 38⟩)
  | 183,24,69 => some (.old ⟨false, false, 2⟩)
  | 183,24,70 => some (.old ⟨false, false, 29⟩)
  | 183,24,71 => some (.old ⟨false, true, 57⟩)
  | 183,24,72 => some (.old ⟨false, true, 86⟩)
  | 183,24,73 => some (.old ⟨false, true, 123⟩)
  | 183,25,69 => some (.old ⟨false, false, 19⟩)
  | 183,25,70 => some (.old ⟨false, true, 47⟩)
  | 183,25,71 => some (.old ⟨false, true, 75⟩)
  | 183,25,72 => some (.old ⟨false, true, 104⟩)
  | 183,25,73 => some (.old ⟨false, true, 134⟩)
  | 183,25,74 => some (.old ⟨false, true, 172⟩)
  | 184,23,70 => some (.old ⟨false, false, 1⟩)
  | 184,23,71 => some (.old ⟨false, false, 29⟩)
  | 184,24,70 => some (.old ⟨false, false, 20⟩)
  | 184,24,71 => some (.old ⟨false, true, 48⟩)
  | 184,24,72 => some (.old ⟨false, true, 77⟩)
  | 184,25,69 => some (.old ⟨false, false, 9⟩)
  | 184,25,70 => some (.old ⟨false, true, 37⟩)
  | 184,25,71 => some (.old ⟨false, true, 66⟩)
  | 184,25,72 => some (.old ⟨false, true, 95⟩)
  | 184,25,73 => some (.old ⟨false, true, 125⟩)
  | 185,23,71 => some (.old ⟨false, false, 19⟩)
  | 186,24,71 => some (.old ⟨false, false, 27⟩)
  | 186,24,72 => some (.old ⟨false, true, 57⟩)
  | 186,25,70 => some (.old ⟨false, false, 15⟩)
  | 186,25,71 => some (.old ⟨false, true, 44⟩)
  | 186,25,72 => some (.old ⟨false, true, 74⟩)
  | 186,25,73 => some (.old ⟨false, true, 105⟩)
  | 187,24,71 => some (.old ⟨false, false, 16⟩)
  | 187,25,70 => some (.old ⟨false, false, 5⟩)
  | 187,25,71 => some (.old ⟨false, false, 33⟩)
  | 187,25,72 => some (.old ⟨false, true, 63⟩)
  | 188,24,71 => some (.old ⟨false, false, 5⟩)
  | 188,25,71 => some (.old ⟨false, false, 23⟩)
  | 188,25,72 => some (.old ⟨false, true, 52⟩)
  | 190,25,71 => some (.old ⟨false, false, 1⟩)
  | 190,25,72 => some (.old ⟨false, false, 30⟩)
  | _,_,_ => none

end Erdos556External.TeamC68Tables
