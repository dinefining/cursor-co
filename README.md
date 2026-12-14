# Cursor & Co.

A little line of ink people that follows your cursor, or your finger.

**[Try it](https://dinefining.github.io/cursor-co/)**

![Cursor & Co.](og.png)

A Maybe Machine by [Ravi Popat](https://ravipopat.info) · [maybemachines.com](https://maybemachines.com)

## Try it

Open [the live page](https://dinefining.github.io/cursor-co/), or `index.html` in a browser. The settings, info and code buttons sit in the bottom-left corner.

## On your site

Set them up in the settings, then open **JS** and **Copy code**: one script tag with everything in it. Paste it just before `</body>`.

Or load the file yourself:

```html
<script src="cursor-and-co.js"></script>
<script>
  CursorAndCo.start({ people: 5, dog: 1, cat: 1, balloon: 1 });
</script>
```

- `CursorAndCo.start(settings)` starts the line.
- `CursorAndCo.set(settings)` changes settings live.
- `CursorAndCo.stop()` takes it away.

It draws on a see-through layer that never takes a click. Add `data-cursor-ignore` to anything the cursor shouldn't lead them over. No libraries and nothing to load.

## Settings

| Setting | Default | What it does |
| --- | --- | --- |
| `people` | `7` | How many people in the line (0–12). At 0, the dogs and cats walk on their own. |
| `size` | `1.2` | How big they are. |
| `gap` | `19` | Space between people. |
| `speed` | `1` | Walking pace. |
| `dog`, `cat`, `balloon` | `1` | How many of each (0–3). |
| `ink` | `'#1a1817'` | Ink colour. |
| `paper` | `'#ffffff'` | Fills the white coats and faces; match it to your background. |
| `chatter` | `1` | 0 silent, 1 now and then, 2 chatty, 3 talkative. |
| `wander` | `0` | Seconds of a still cursor before they wander off (0 = they wait). |
| `birds`, `wind`, `offLead`, `poke` | `true` | Birds, gusts of wind, the dog running off, clicking someone to poke them. |
| `devices` | `'all'` | `'all'`, `'mouse'` or `'touch'`. |
| `reducedMotion` | `true` | Sit out when the visitor asks for less motion. |
| `layer` | `'top'` | `'top'` or `'behind'` your page. |

## Files

- `index.html`: the playground, with settings.
- `cursor-and-co.js`: the whole thing, in one file.
- `og.png`, `favicon.svg`, `apple-touch-icon.png`: the share image and icons.

## Publishing

In the repo's **Settings → Pages**, set the source to the `main` branch, root folder. It goes live at https://dinefining.github.io/cursor-co/ (the share image links assume the repo is called `cursor-co`).
